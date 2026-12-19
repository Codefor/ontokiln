//! Build observations and opt-in, separately distributed rule receipts.
//! These do not change the Pack bytes or the existing publication gate.
use crate::engine::{OntologyEngine, explain};
use anyhow::{Result, ensure};
use ontokiln_compiler::v4_materialize::incremental;
pub use ontokiln_compiler::v4_materialize::incremental::{
    Mode as RebuildMode, Report as RebuildReport,
};
use ontokiln_compiler::{
    Materialization, Rule, Source,
    v4::{BuildPhase, prepare_sources},
};
use ontokiln_pack::v4::PackV4;
use serde::{Deserialize, Serialize};
use std::{
    sync::mpsc::{self, RecvTimeoutError, Sender},
    thread::{Builder, JoinHandle},
    time::{Duration, Instant},
};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Recipe {
    pub format: String,
    pub semantic_fingerprint: String,
    pub source_tree_digest: String,
    pub profile: String,
    pub rules: Vec<Rule>,
}

impl Recipe {
    pub fn new(pack: &PackV4, rules: &[Rule]) -> Result<Self> {
        let meta = pack.metadata();
        let receipt = Self {
            format: "ontokiln-recipe/v1".into(),
            semantic_fingerprint: meta.semantic_fingerprint.clone(),
            source_tree_digest: meta.source_tree_digest.clone(),
            profile: meta.profile_id.clone(),
            rules: rules.to_vec(),
        };
        receipt.explainer(pack)?;
        Ok(receipt)
    }

    /// Validate both receipt identity and reconstructed ordered Rule IR.
    pub fn explainer<'a>(&self, pack: &'a PackV4) -> Result<explain::Explainer<'a>> {
        let meta = pack.metadata();
        ensure!(
            self.format == "ontokiln-recipe/v1"
                && self.profile == meta.profile_id
                && self.semantic_fingerprint == meta.semantic_fingerprint
                && self.source_tree_digest == meta.source_tree_digest,
            explain::Error::SnapshotMismatch
        );
        Ok(explain::Explainer::new(pack, &self.rules)?)
    }
}

#[derive(Serialize)]
pub struct Phase {
    pub phase: &'static str,
    pub elapsed_ms: f64,
    /// Linux process RSS at the end of this phase.
    pub rss_kib: Option<u64>,
    /// Maximum of start, periodic and end samples, not allocator high water.
    pub sampled_peak_kib: Option<u64>,
    /// Null if /proc is unavailable or a sampling thread could not start.
    pub sample_interval_ms: Option<u64>,
    pub samples: u64,
}

const INTERVAL_MS: u64 = 10;

fn rss() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    status.lines().find_map(|line| {
        line.strip_prefix("VmRSS:")?
            .split_whitespace()
            .next()?
            .parse()
            .ok()
    })
}

type Worker = (Sender<()>, JoinHandle<(Option<u64>, u64)>);

/// An opt-in, phase-local sampler. No process-global reset, no worker left
/// behind after failures. RSS includes unrelated work in the same process.
pub struct Measurement {
    start: Instant,
    initial: Option<u64>,
    worker: Option<Worker>,
}

impl Measurement {
    pub fn start() -> Self {
        let initial = rss();
        let worker = initial.and_then(|_| {
            let (tx, rx) = mpsc::channel();
            let handle = Builder::new()
                .name("ontokiln-rss".into())
                .spawn(move || {
                    let mut peak = None;
                    let mut count = 0;
                    while let Err(RecvTimeoutError::Timeout) =
                        rx.recv_timeout(Duration::from_millis(INTERVAL_MS))
                    {
                        if let Some(value) = rss() {
                            peak = peak.max(Some(value));
                            count += 1;
                        }
                    }
                    (peak, count)
                })
                .ok()?;
            Some((tx, handle))
        });
        Self {
            initial,
            worker,
            start: Instant::now(),
        }
    }

    fn stop(&mut self) -> Option<(Option<u64>, u64)> {
        let (sender, handle) = self.worker.take()?;
        drop(sender);
        handle.join().ok()
    }

    pub fn finish(mut self, phase: &'static str) -> Phase {
        self.collect(phase)
    }

    fn collect(&mut self, phase: &'static str) -> Phase {
        let elapsed_ms = self.start.elapsed().as_secs_f64() * 1000.;
        let rss_kib = rss();
        let periodic = self.stop();
        let (peak, count) = periodic.unwrap_or_default();
        Phase {
            phase,
            elapsed_ms,
            rss_kib,
            sampled_peak_kib: peak.max(self.initial).max(rss_kib),
            sample_interval_ms: periodic.map(|_| INTERVAL_MS),
            samples: count + u64::from(self.initial.is_some()) + u64::from(rss_kib.is_some()),
        }
    }
}
impl Drop for Measurement {
    fn drop(&mut self) {
        self.stop();
    }
}

/// Observe the same normalization, positive fixpoint and Pack assembly as
/// OntologyEngine::build. A failed phase never yields an engine or receipt.
pub fn build(
    sources: &[Source],
    profile: &str,
    rules: &[Rule],
) -> Result<(OntologyEngine, Materialization, Vec<Phase>)> {
    let mut meter = BuildMeter::new();
    let prepared = prepare_sources(sources)?;
    let (pack, stats) = prepared.build_observed(&[], profile, rules, |phase| meter.enter(phase))?;
    let (engine, phases) = meter.finish(pack)?;
    Ok((engine, stats, phases))
}

/// Use a trusted, complete previous engine and the entire new input list.
/// No files are published by this function. Use verify_rebuild before saving
/// when an independent full build is required.
pub fn rebuild(
    previous: &OntologyEngine,
    sources: &[Source],
    profile: &str,
    rules: &[Rule],
) -> Result<(OntologyEngine, Materialization, RebuildReport)> {
    let (pack, stats, report) =
        incremental::rebuild(previous.pack(), sources, profile, rules, |_| {})?;
    Ok((OntologyEngine::from_pack(pack)?, stats, report))
}

pub fn rebuild_observed(
    previous: &OntologyEngine,
    sources: &[Source],
    profile: &str,
    rules: &[Rule],
) -> Result<(OntologyEngine, Materialization, RebuildReport, Vec<Phase>)> {
    let mut meter = BuildMeter::new();
    let (pack, stats, report) =
        incremental::rebuild(previous.pack(), sources, profile, rules, |phase| {
            meter.enter(phase)
        })?;
    let (engine, phases) = meter.finish(pack)?;
    Ok((engine, stats, report, phases))
}

/// Reparse all sources and recompute all rules without consulting the cache.
/// Check the full physical dataset, even where the union would hide a change.
pub fn verify_rebuild(
    candidate: &OntologyEngine,
    sources: &[Source],
    profile: &str,
    rules: &[Rule],
) -> Result<()> {
    let (fresh, _) = OntologyEngine::build(sources, profile, rules)?;
    let (a, b) = (candidate.pack(), fresh.pack());
    ensure!(
        a.metadata() == b.metadata() && a.terms() == b.terms() && a.quad_count() == b.quad_count(),
        "full rebuild mismatch in metadata, dictionary or row count"
    );
    for i in 0..a.quad_count() {
        ensure!(
            a.quad(i) == b.quad(i)
                && a.is_asserted(i) == b.is_asserted(i)
                && a.sources(i) == b.sources(i),
            "full rebuild mismatch at physical row {i}"
        );
    }
    Ok(())
}

struct BuildMeter {
    phases: Vec<Phase>,
    start: Measurement,
    name: &'static str,
}

impl BuildMeter {
    fn new() -> Self {
        Self {
            phases: vec![],
            start: Measurement::start(),
            name: "prepare",
        }
    }
    fn enter(&mut self, phase: BuildPhase) {
        self.phases.push(self.start.collect(self.name));
        self.start = Measurement::start();
        self.name = match phase {
            BuildPhase::Normalize => "normalize",
            BuildPhase::Materialize => "materialize",
            BuildPhase::Pack => "pack",
        };
    }
    fn finish(mut self, pack: PackV4) -> Result<(OntologyEngine, Vec<Phase>)> {
        self.phases.push(self.start.finish(self.name));
        let init = Measurement::start();
        let engine = OntologyEngine::from_pack(pack)?;
        self.phases.push(init.finish("initialize"));
        Ok((engine, self.phases))
    }
}

impl Recipe {
    /// Accept a standalone recipe or the complete build response.
    pub fn read(path: &std::path::Path) -> Result<Self> {
        let mut body: serde_json::Value = serde_json::from_slice(&std::fs::read(path)?)?;
        if let Some(nested) = body.get_mut("recipe") {
            return Ok(serde_json::from_value(nested.take())?);
        }
        Ok(serde_json::from_value(body)?)
    }
}
