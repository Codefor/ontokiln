//! Build observations and opt-in, separately distributed rule receipts.
//! These do not change the Pack bytes or the existing publication gate.
use crate::engine::{OntologyEngine, explain};
use anyhow::{Result, ensure};
use ontokiln_compiler::{
    Materialization, Rule, Source,
    v4::{BuildPhase, prepare_sources},
};
use ontokiln_pack::v4::PackV4;
use serde::{Deserialize, Serialize};
use std::time::Instant;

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
    /// Process-wide, end-of-phase sample on Linux. Not a phase peak.
    pub rss_kib: Option<u64>,
}
impl Phase {
    pub fn finish(phase: &'static str, start: Instant) -> Self {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.;
        let rss_kib = std::fs::read_to_string("/proc/self/status")
            .ok()
            .and_then(|s| {
                s.lines().find_map(|l| {
                    l.strip_prefix("VmRSS:")?
                        .split_whitespace()
                        .next()?
                        .parse()
                        .ok()
                })
            });
        Self {
            phase,
            elapsed_ms,
            rss_kib,
        }
    }
}

/// Observe the same normalization, positive fixpoint and Pack assembly as
/// OntologyEngine::build. A failed phase never yields an engine or receipt.
pub fn build(
    sources: &[Source],
    profile: &str,
    rules: &[Rule],
) -> Result<(OntologyEngine, Materialization, Vec<Phase>)> {
    let mut phases = Vec::new();
    let mut start = Instant::now();
    let mut name = "prepare";
    let prepared = prepare_sources(sources)?;
    let (pack, stats) = prepared.build_observed(&[], profile, rules, |phase| {
        phases.push(Phase::finish(name, start));
        name = match phase {
            BuildPhase::Normalize => "normalize",
            BuildPhase::Materialize => "materialize",
            BuildPhase::Pack => "pack",
        };
        start = Instant::now();
    })?;
    phases.push(Phase::finish(name, start));
    let init = Instant::now();
    let engine = OntologyEngine::from_pack(pack)?;
    phases.push(Phase::finish("initialize", init));
    Ok((engine, stats, phases))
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
