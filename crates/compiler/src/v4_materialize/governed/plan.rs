//! Planning uses interval endpoints only. No row sampling or speculative joins.
use super::{
    Cell, Program, Task, access_cost,
    budget::{Limits, Stop, room},
    hash_words,
};
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Choice {
    Bind,
    Hash,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Access {
    Scan,
    Spo,
    Pos,
    Osp,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Step {
    pub atom: usize,
    pub access: Access,
    pub physical_width: u64,
    pub incoming: u64,
    pub predicted_matches: u64,
    pub work: u64,
    pub hash_slot: Option<usize>,
    pub(super) offset: usize,
}
#[derive(Debug, Serialize)]
pub struct Plan {
    pub steps: Vec<Vec<Step>>,
    pub work: u64,
    pub scratch_bytes: u64,
    pub estimated_bytes: u64,
    pub estimated_rows: u64,
    pub(super) maximum_bytes: u64,
    pub(super) heads: usize,
}
#[derive(Debug, Serialize)]
pub struct Forecast {
    pub bind: Plan,
    pub hash: Option<Plan>,
    pub recursive: bool,
    pub probe_bound: u64,
}

fn keyed(index: u64, scan: u64) -> bool {
    index < scan
}
fn prefer_hash(bind: bool, hash: bool, a: u64, b: u64) -> bool {
    hash && (!bind || b < a)
}
fn access(mask: [bool; 3]) -> Access {
    match mask {
        [true, true, _] | [true, false, false] => Access::Spo,
        [_, true, _] => Access::Pos,
        [_, _, true] => Access::Osp,
        _ => Access::Scan,
    }
}
const MAX_BYTES: u64 = u32::MAX as u64 * 4;

impl Forecast {
    pub(super) fn plan(&self, choice: Choice) -> &Plan {
        match choice {
            Choice::Bind => &self.bind,
            Choice::Hash => self.hash.as_ref().expect("selected hash plan"),
        }
    }
    pub fn choose(&self, limits: Limits) -> Result<Choice, Stop> {
        let available = limits.bytes.min(MAX_BYTES);
        let fits = |plan: &Plan| {
            room(0, plan.estimated_bytes, available) && room(0, plan.work, limits.work)
        };
        let bind = fits(&self.bind);
        if let Some(other) = &self.hash
            && prefer_hash(bind, fits(other), self.bind.work, other.work)
        {
            return Ok(Choice::Hash);
        }
        if bind {
            return Ok(Choice::Bind);
        }
        if self.bind.estimated_bytes > available
            && self
                .hash
                .as_ref()
                .is_none_or(|p| p.estimated_bytes > available)
        {
            Err(Stop::AdmissionBytes)
        } else {
            Err(Stop::AdmissionWork)
        }
    }
    pub(super) fn reservation(&self, choice: Choice, limits: Limits) -> u64 {
        (self
            .plan(choice)
            .maximum_bytes
            .min(limits.bytes)
            .min(MAX_BYTES)
            / 4)
            * 4
    }
}

fn multiply(a: u64, b: u64) -> u64 {
    u64::try_from(super::repeat_cost(a.into(), b.into())).unwrap_or(u64::MAX)
}

impl Task<'_> {
    pub(super) fn forecast(&self) -> Forecast {
        let bind = self.cost(false);
        let hash = self.cost(true);
        let any = hash.steps.iter().flatten().any(|s| s.hash_slot.is_some());
        Forecast {
            bind,
            hash: any.then_some(hash),
            recursive: self.dynamic.iter().flatten().any(|&b| b),
            probe_bound: self.probes,
        }
    }

    fn cost(&self, hashed: bool) -> Plan {
        let mut steps = Vec::new();
        let mut scratch = 0u64;
        let mut total = 0u64;
        let mut output = 0u64;
        let mut upper = 0u64;
        for (rule, p) in self.program.iter().enumerate() {
            let widths = &self.widths[rule];
            let mut order = Vec::new();
            let mut used = [false; 16];
            let mut bound = [false; 64];
            let mut parents = 1u64;
            let mut maximum = 1u64;
            // Greedy left-deep order. Compare every remaining input under
            // the current bindings. Break ties by fanout and source order.
            for _ in &p.body {
                let step = (0..p.body.len())
                    .filter(|&i| !used[i])
                    .map(|i| self.step(p, i, widths[i], &bound, parents, hashed))
                    .min_by_key(|s| (s.work, s.predicted_matches, s.physical_width, s.atom))
                    .unwrap();
                let i = step.atom;
                used[i] = true;
                for c in p.body[i] {
                    if let Cell::Var(slot) = c {
                        bound[slot] = true;
                    }
                }
                total = total.saturating_add(step.work);
                parents = step.predicted_matches;
                maximum = multiply(maximum, widths[i]);
                order.push(step);
            }
            // A rule emits a checked head, looks up existing physical
            // assertions and probes the output set. Later rounds are data-dependent.
            let terminal = if self.is_rules() {
                3 + 2 * self.probes + p.filters.len() as u64
            } else {
                1
            };
            total = total.saturating_add(multiply(parents, terminal));
            output = output.saturating_add(parents);
            upper = upper.saturating_add(maximum);
            steps.push(order);
        }
        let heads = if self.is_rules() {
            output.clamp(1, 65536) as usize
        } else {
            0
        };
        scratch += heads as u64;
        total = total.saturating_add(heads as u64);
        for step in steps.iter_mut().flatten().filter(|s| s.hash_slot.is_some()) {
            step.offset = scratch as usize;
            scratch = scratch.saturating_add(hash_words(step.physical_width));
        }
        let scratch_bytes = scratch.saturating_mul(4);
        let possible = |rows: u64| rows.saturating_sub(self.skip).min(self.limit);
        let estimated_rows = possible(output);
        let row_bytes = self.row_words() as u64 * 4;
        let estimated_bytes = scratch_bytes.saturating_add(multiply(row_bytes, estimated_rows));
        let maximum_bytes = if self.is_rules() {
            MAX_BYTES
        } else {
            scratch_bytes.saturating_add(multiply(row_bytes, possible(upper)))
        };
        Plan {
            steps,
            work: if self.limit == 0 { 0 } else { total },
            scratch_bytes,
            estimated_bytes,
            estimated_rows,
            maximum_bytes,
            heads,
        }
    }

    fn step(
        &self,
        p: &Program,
        i: usize,
        width: u64,
        bound: &[bool; 64],
        parents: u64,
        hashed: bool,
    ) -> Step {
        let atom = p.body[i];
        let n = self.pack.quad_count() as u64;
        let fixed = |c: Cell| matches!(c, Cell::Fixed(_));
        let known = |c: Cell| match c {
            Cell::Fixed(_) => true,
            Cell::Var(v) => bound[v],
        };
        let mask = |f: &dyn Fn(Cell) -> bool| [f(atom[1]), f(atom[2]), f(atom[3])];
        let index = access(mask(&known));
        let slot = atom[1..].iter().find_map(|c| match *c {
            Cell::Var(v) if bound[v] => Some(v),
            _ => None,
        });
        // Uniform independent values are only an estimate. The execution
        // guard below the planner checks each real interval and collision.
        let fan = if slot.is_some() {
            width.div_ceil((self.pack.term_count() as u64).max(1))
        } else {
            width
        };
        // A slice can stop early. Clip an unfiltered full scan only when
        // there is no fresh join key. Visibility and skew can still cause
        // extra work, so the runtime guard remains mandatory.
        let demand = self.limit.saturating_add(self.skip);
        let fan = fan.min(demand);
        let n = if slot.is_none() && width == n {
            n.min(demand)
        } else {
            n
        };
        let predicted_matches = multiply(parents, fan).min(demand);
        let each = access_cost(self.probes, fan);
        let use_key = index != Access::Scan && keyed(each, n);
        let reads = if use_key { each } else { n };
        let work = multiply(parents, reads);
        let mut step = Step {
            atom: i,
            access: if use_key { index } else { Access::Scan },
            physical_width: width,
            incoming: parents,
            predicted_matches,
            work,
            hash_slot: None,
            offset: 0,
        };
        if hashed
            && parents > 1
            && width > 0
            && let Some(slot) = slot
        {
            let static_index = access(mask(&fixed));
            let cost = access_cost(self.probes, width);
            let seek = static_index != Access::Scan && keyed(cost, n);
            let build = if seek { cost } else { n };
            let alternative = hash_words(width)
                .saturating_add(build)
                .saturating_add(multiply(parents, 1 + fan));
            if alternative < work {
                step.work = alternative;
                step.access = if seek { static_index } else { Access::Scan };
                step.hash_slot = Some(slot);
            }
        }
        step
    }
}
