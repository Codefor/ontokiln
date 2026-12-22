//! Immutable Pack v4 identity and runtime capabilities.
use anyhow::{Context, Result};
use ontokiln_pack::v4::{FORMAT_VERSION, PackV4, stream};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::path::Path;

pub fn kernel() -> Value {
    json!({
        "contract_version": "ontokiln-core/v4",
        "version": env!("CARGO_PKG_VERSION"),
        "source_revision": env!("ONTOKILN_BUILD_REVISION"),
        "kernel_sha256": env!("ONTOKILN_KERNEL_SHA256"),
        "pack_version": FORMAT_VERSION,
        "capabilities": [
            "rdf-pack/v4", "rdf-dataset-union/v1", "rdf-source-preparation/v1", "rdf-source-type-selection/v1",
            "sparql/v1", "sparql-lateral/v1", "shacl/v1", "positive-rules/v1", crate::artifact::CONTRACT,
            "controlled-query/v1", "shacl-provenance/v1", "ontokiln-recipe/v1",
            "ontokiln-scenario/v1", "ontokiln-pack-diff/v1"
        ]
    })
}

pub fn inspect(path: &Path) -> Result<Value> {
    match stream::open(path).with_context(|| format!("read {}", path.display()))? {
        stream::Source::Inline(bytes) => inspect_bytes(&bytes),
        stream::Source::Large(file) => {
            let data = file.decode(None)?;
            Ok(json!({
                "pack_version": FORMAT_VERSION,
                "pack_sha256": data.digest,
                "terms": data.pack.term_count(),
                "quads": data.pack.quad_count(),
                "metadata": data.pack.metadata(),
                "kernel": kernel()
            }))
        }
    }
}

// The name may be atomically replaced after opening. No path is available here.
fn inspect_bytes(bytes: &[u8]) -> Result<Value> {
    let pack = PackV4::from_bytes(bytes)?;
    let digest = format!("{:x}", Sha256::digest(bytes));
    Ok(json!({
        "pack_version": FORMAT_VERSION,
        "pack_sha256":digest,
        "terms":pack.term_count(),
        "quads":pack.quad_count(),
        "metadata":pack.metadata(),
        "kernel":kernel()
    }))
}
