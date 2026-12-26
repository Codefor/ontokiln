//! Shared Pack descriptor. Publication envelopes and trust policy belong to callers.
use anyhow::{Context, Result, ensure};
use ontokiln_pack::v4::{FORMAT_VERSION, Metadata, PackV4, stream};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::HashSet, path::Path};

mod binding;
use binding::Format;

struct PackFormat;

impl binding::Format<PackV4, Value, String, anyhow::Error> for PackFormat {
    fn digest(bytes: &[u8]) -> String {
        format!("{:x}", Sha256::digest(bytes))
    }

    fn decode(bytes: &[u8]) -> Result<(PackV4, Value)> {
        PackV4::from_bytes_with_metadata(bytes)
    }

    fn same_digest(actual: &String, expected: &String) -> bool {
        actual == expected
    }

    fn same_metadata(actual: &Value, expected: &Value) -> bool {
        actual == expected
    }
}

pub const CONTRACT: &str = "pack-artifact-manifest/v1";
pub const SCHEMA: &str = include_str!("../contracts/pack-artifact-manifest-v1.schema.json");

/// The public projection shared by build manifests and publication envelopes.
/// Outer and inventory extensions remain caller-owned; this is not a normalized envelope.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PackManifest {
    pub pack_version: u32,
    pub compiler: Value,
    pub metadata: Value,
    pub pack: PackInventory,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PackInventory {
    pub sha256: String,
    pub bytes: u64,
}

pub fn schema() -> Value {
    serde_json::from_str(SCHEMA).expect("embedded artifact contract")
}

fn hex(value: &str, length: usize) -> bool {
    value.len() == length
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn validate_compiler(compiler: &Value) -> Result<()> {
    ensure!(
        compiler.is_object()
            && compiler["contract_version"] == "ontokiln-core/v4"
            && compiler["pack_version"].as_u64() == Some(u64::from(FORMAT_VERSION))
            && compiler["version"].as_str().is_some_and(|s| !s.is_empty())
            && compiler["source_revision"]
                .as_str()
                .is_some_and(|s| hex(s, 40))
            && compiler["kernel_sha256"]
                .as_str()
                .is_some_and(|s| hex(s, 64)),
        "PACK_MANIFEST_INVALID|invalid compiler identity"
    );
    if let Some(capabilities) = compiler.get("capabilities") {
        ensure!(
            capabilities
                .as_array()
                .is_some_and(|items| items.iter().all(Value::is_string)),
            "PACK_MANIFEST_INVALID|invalid compiler capabilities"
        );
    }
    Ok(())
}

pub fn validate_manifest(value: &Value) -> Result<PackManifest> {
    let manifest: PackManifest = serde_json::from_value(json!({
        "pack_version": value["pack_version"],
        "compiler": value["compiler"],
        "metadata": value["metadata"],
        "pack": {"sha256": value["pack"]["sha256"], "bytes": value["pack"]["bytes"]}
    }))
    .context("PACK_MANIFEST_INVALID")?;
    ensure!(
        manifest.pack_version == FORMAT_VERSION,
        "PACK_MANIFEST_INVALID|unsupported Pack descriptor version"
    );
    validate_compiler(&manifest.compiler)?;
    ensure!(
        manifest.pack.bytes > 0 && hex(&manifest.pack.sha256, 64),
        "PACK_MANIFEST_INVALID|invalid Pack inventory"
    );
    let metadata: Metadata = serde_json::from_value(manifest.metadata.clone())
        .context("PACK_MANIFEST_INVALID|invalid metadata")?;
    ensure!(
        manifest
            .metadata
            .as_object()
            .is_some_and(|fields| fields.keys().all(|key| matches!(
                key.as_str(),
                "semantics"
                    | "profile_id"
                    | "fixpoint_reached"
                    | "source_tree_digest"
                    | "semantic_fingerprint"
                    | "documents"
            )))
            && metadata.semantics == "rdf-dataset-union/v1"
            && !metadata.profile_id.is_empty()
            && metadata.fixpoint_reached
            && hex(&metadata.source_tree_digest, 64)
            && hex(&metadata.semantic_fingerprint, 64),
        "PACK_MANIFEST_INVALID|unsupported or incomplete metadata"
    );
    let mut document_ids = HashSet::new();
    for (document, value) in metadata.documents.iter().zip(
        manifest.metadata["documents"]
            .as_array()
            .context("PACK_MANIFEST_INVALID")?,
    ) {
        ensure!(
            !document.document_id.is_empty()
                && document_ids.insert(&document.document_id)
                && !document.format.is_empty()
                && hex(&document.sha256, 64)
                && value
                    .as_object()
                    .is_some_and(|fields| fields.keys().all(|key| matches!(
                        key.as_str(),
                        "document_id" | "sha256" | "format" | "base_iri"
                    ))),
            "PACK_MANIFEST_INVALID|invalid source document"
        );
    }
    Ok(manifest)
}

/// Describe bytes produced by the caller's original compiler, never by inference
/// from the reader currently inspecting the file. This does not authenticate that identity.
pub fn describe_pack(path: &Path, compiler: &Value) -> Result<PackManifest> {
    validate_compiler(compiler)?;
    let input = stream::open(path)
        .with_context(|| format!("PACK_MANIFEST_MISMATCH|read {}", path.display()))?;
    let observed = match input {
        stream::Source::Inline(bytes) => {
            binding::observe::<_, _, _, _, PackFormat>(&bytes).context("PACK_MANIFEST_MISMATCH")?
        }
        stream::Source::Large(file) => {
            let data = file.decode(None).context("PACK_MANIFEST_MISMATCH")?;
            binding::Observation {
                bytes: data.bytes,
                digest: data.digest,
                metadata: serde_json::from_slice(&data.metadata)
                    .context("PACK_MANIFEST_MISMATCH")?,
            }
        }
    };
    let manifest = PackManifest {
        pack_version: FORMAT_VERSION,
        compiler: compiler.clone(),
        metadata: observed.metadata,
        pack: PackInventory {
            sha256: observed.digest,
            bytes: observed.bytes as u64,
        },
    };
    validate_manifest(&serde_json::to_value(&manifest)?)?;
    Ok(manifest)
}

/// Validate inventory and decode exactly those bytes before exposing a Pack.
pub fn load_pack(path: &Path, manifest: &Value) -> Result<PackV4> {
    let manifest = validate_manifest(manifest)?;
    let input = stream::open(path)
        .with_context(|| format!("PACK_MANIFEST_MISMATCH|read {}", path.display()))?;
    let expected = usize::try_from(manifest.pack.bytes)
        .context("PACK_MANIFEST_MISMATCH|Pack bytes or digest differ")?;
    let bytes = match input {
        stream::Source::Inline(bytes) => bytes,
        stream::Source::Large(file) => {
            let data = file
                .decode(Some((expected, &manifest.pack.sha256)))
                .map_err(|err| anyhow::anyhow!("PACK_MANIFEST_MISMATCH|{err:#}"))?;
            let actual: Value =
                serde_json::from_slice(&data.metadata).context("PACK_MANIFEST_MISMATCH")?;
            ensure!(
                PackFormat::same_metadata(&actual, &manifest.metadata),
                "PACK_MANIFEST_MISMATCH|Pack metadata differ"
            );
            return Ok(data.pack);
        }
    };
    match binding::bind::<_, _, _, _, PackFormat>(
        &bytes,
        expected,
        &manifest.pack.sha256,
        &manifest.metadata,
    ) {
        binding::ArtifactBinding::InventoryMismatch => {
            anyhow::bail!("PACK_MANIFEST_MISMATCH|Pack bytes or digest differ")
        }
        binding::ArtifactBinding::DecodeFailed(error) => {
            Err(error.context("PACK_MANIFEST_MISMATCH"))
        }
        binding::ArtifactBinding::MetadataMismatch => {
            anyhow::bail!("PACK_MANIFEST_MISMATCH|Pack metadata differ")
        }
        binding::ArtifactBinding::Bound(pack) => Ok(pack),
    }
}
