//! A loan covers a single fixed-capacity vector, including returned IDs.
//! Never grow that vector, even if the allocator happens to return extra capacity.
use super::plan::{Choice, Forecast};
use serde::Serialize;
use std::{
    fmt,
    sync::atomic::{AtomicU64, Ordering},
};

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Limits {
    pub work: u64,
    pub bytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Stop {
    AdmissionWork,
    AdmissionBytes,
    Busy,
    Allocation,
    Work,
    Bytes,
    InvalidHead,
}

/// Counts include any discarded attempt. Answer::count reports the final output.
#[derive(Clone, Copy, Debug, Default, Serialize)]
pub struct Usage {
    pub work: u64,
    pub reserved_bytes: u64,
    pub peak_bytes: u64,
    pub intervals: u64,
    pub physical_rows: u64,
    pub hash_visits: u64,
    pub delta_visits: u64,
    /// Full solution mappings before DISTINCT, OFFSET or counting.
    pub solutions: u64,
    pub optional_probes: u64,
    pub optional_misses: u64,
    pub filter_ops: u64,
    pub distinct_probes: u64,
    pub distinct_visits: u64,
    pub rounds: u64,
}

#[derive(Debug, Serialize)]
pub struct Rejected {
    pub reason: Stop,
    pub plan: Option<Choice>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub retried_from: Option<Choice>,
    pub usage: Usage,
}

impl fmt::Display for Rejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "governed execution stopped: {:?}", self.reason)
    }
}
impl std::error::Error for Rejected {}

// K16. Check subtraction before computing it. Addition happens only on success.
pub(super) fn room(used: u64, increment: u64, cap: u64) -> bool {
    used <= cap && increment <= cap - used
}

// K24. A retry must actually release scratch space and stay in this lease.
pub(super) fn reclaimable(primary: u64, fallback: u64, need: u64, held: u64) -> bool {
    fallback < primary && need <= held
}
fn raise_peak(prior: u64, current: u64) -> bool {
    current > prior
}

/// Share one pool across readers. A successful answer owns its reservation
/// until the last read, even if execution has already finished.
pub struct Governor {
    limit: u64,
    live: AtomicU64,
}

impl Governor {
    pub fn new(limit: u64) -> Self {
        Self {
            limit,
            live: AtomicU64::new(0),
        }
    }
    pub fn live_bytes(&self) -> u64 {
        self.live.load(Ordering::Acquire)
    }
    pub(super) fn admit(
        &self,
        forecast: &Forecast,
        limits: Limits,
    ) -> Result<(Choice, Memory<'_>), Stop> {
        let desired = forecast.choose(limits)?;
        let mut used = self.live_bytes();
        loop {
            let available = self.limit - used;
            // A concurrent request may make the hash plan infeasible.
            let local = Limits {
                bytes: limits.bytes.min(available),
                ..limits
            };
            let choice = if local.bytes == limits.bytes {
                desired
            } else {
                forecast.choose(local).map_err(|_| Stop::Busy)?
            };
            let bytes = forecast.reservation(choice, local);
            if !room(used, bytes, self.limit) {
                return Err(Stop::Busy);
            }
            match self.live.compare_exchange_weak(
                used,
                used + bytes,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    let lease = Lease { pool: self, bytes };
                    return Memory::new(lease, limits.work).map(|m| (choice, m));
                }
                Err(observed) => used = observed,
            }
        }
    }
}

struct Lease<'g> {
    pool: &'g Governor,
    bytes: u64,
}
impl Drop for Lease<'_> {
    fn drop(&mut self) {
        self.pool.live.fetch_sub(self.bytes, Ordering::AcqRel);
    }
}

pub(super) struct Memory<'g> {
    // Rust drops fields in declaration order. Release only after deallocation.
    cells: Vec<u32>,
    lease: Lease<'g>,
    limit: u64,
    pub(super) usage: Usage,
}
impl<'g> Memory<'g> {
    fn new(lease: Lease<'g>, limit: u64) -> Result<Self, Stop> {
        let mut cells = Vec::new();
        let words = usize::try_from(lease.bytes / 4).map_err(|_| Stop::Allocation)?;
        cells
            .try_reserve_exact(words)
            .map_err(|_| Stop::Allocation)?;
        if cells.capacity() != words {
            return Err(Stop::Allocation);
        }
        let usage = Usage {
            reserved_bytes: lease.bytes,
            ..Usage::default()
        };
        Ok(Self {
            cells,
            lease,
            limit,
            usage,
        })
    }
    pub(super) fn can_charge(&self, amount: u64) -> bool {
        room(self.usage.work, amount, self.limit)
    }
    #[inline]
    pub(super) fn charge(&mut self, amount: u64) -> Result<(), Stop> {
        if !room(self.usage.work, amount, self.limit) {
            return Err(Stop::Work);
        }
        self.usage.work += amount;
        Ok(())
    }
    fn check(&mut self, words: usize) -> Result<(), Stop> {
        let used = self.cells.len() as u64 * 4;
        let bytes = words as u64 * 4;
        if !room(used, bytes, self.lease.bytes) {
            return Err(Stop::Bytes);
        }
        if raise_peak(self.usage.peak_bytes, used + bytes) {
            self.usage.peak_bytes = used + bytes;
        }
        Ok(())
    }
    pub(super) fn rewind(&mut self) {
        self.cells.clear();
    }
    pub(super) fn init(&mut self, words: usize) -> Result<(), Stop> {
        self.check(words)?;
        self.charge(words as u64)?;
        self.cells.resize(words, u32::MAX);
        Ok(())
    }
    pub(super) fn push(&mut self, row: &[u32]) -> Result<(), Stop> {
        self.check(row.len())?;
        self.cells.extend_from_slice(row);
        Ok(())
    }
    pub(super) fn data(&self) -> &[u32] {
        &self.cells
    }
    pub(super) fn slots(&mut self) -> &mut [u32] {
        &mut self.cells
    }
}
