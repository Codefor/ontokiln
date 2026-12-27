//! Frozen writer/reader contract and the real public artifact entry points.
use ontokiln::{artifact, engine::OntologyEngine};
use ontokiln_compiler::v4::Source;
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use tempfile::tempdir;

fn fixture() -> Value {
    serde_json::from_str(include_str!("fixtures/pack-v4-contract/legacy.json")).unwrap()
}

fn frozen_bytes() -> Vec<u8> {
    fixture()["pack_hex"]
        .as_str()
        .unwrap()
        .as_bytes()
        .chunks_exact(2)
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

fn manifest() -> Value {
    let fixture = fixture();
    json!({"pack_version": 4, "compiler": fixture["producer"], "metadata": fixture["metadata"],
           "pack": {"sha256": fixture["pack_sha256"], "bytes": frozen_bytes().len()}})
}

fn write_raw_metadata(path: &std::path::Path, metadata: &Value) -> Value {
    let original = frozen_bytes();
    let mut body = original[52..].to_vec();
    let previous_size = u64::from_le_bytes(body[32..40].try_into().unwrap()) as usize;
    let encoded = serde_json::to_vec(metadata).unwrap();
    body.truncate(body.len() - previous_size);
    body.extend_from_slice(&encoded);
    body[32..40].copy_from_slice(&(encoded.len() as u64).to_le_bytes());
    let mut bytes = original[..12].to_vec();
    bytes.extend_from_slice(&(body.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&Sha256::digest(&body));
    bytes.extend_from_slice(&body);
    fs::write(path, &bytes).unwrap();
    let mut descriptor = manifest();
    descriptor["metadata"] = metadata.clone();
    descriptor["pack"] =
        json!({"sha256": format!("{:x}", Sha256::digest(&bytes)), "bytes": bytes.len()});
    descriptor
}

#[test]
fn raw_metadata_null_is_preserved_by_description_and_verified_load() {
    let root = tempdir().unwrap();
    let path = root.path().join("null.pack");
    let mut metadata = fixture()["metadata"].clone();
    metadata["documents"][0]["base_iri"] = Value::Null;
    let expected = write_raw_metadata(&path, &metadata);
    artifact::validate_manifest(&expected).unwrap();
    assert_rdf(&OntologyEngine::load_pack(&path).unwrap());
    assert_rdf(&OntologyEngine::load_pack_with_manifest(&path, &expected).unwrap());
    let described = artifact::describe_pack(&path, &fixture()["producer"]).unwrap();
    assert_eq!(serde_json::to_value(described).unwrap(), expected);
}

#[test]
fn raw_metadata_unknown_fields_cannot_be_hidden_by_description() {
    let root = tempdir().unwrap();
    let path = root.path().join("unknown.pack");
    for document_field in [false, true] {
        let mut metadata = fixture()["metadata"].clone();
        if document_field {
            metadata["documents"][0]["future_format"] = json!("changed");
        } else {
            metadata["future_semantics"] = json!("changed");
        }
        let mut descriptor = write_raw_metadata(&path, &metadata);
        assert!(artifact::validate_manifest(&descriptor).is_err());
        let error = artifact::describe_pack(&path, &fixture()["producer"]).unwrap_err();
        assert!(format!("{error:#}").contains("PACK_MANIFEST_INVALID"));
        descriptor["metadata"] = fixture()["metadata"].clone();
        let error = artifact::load_pack(&path, &descriptor).err().unwrap();
        assert!(format!("{error:#}").contains("PACK_MANIFEST_MISMATCH"));
    }
}

fn assert_rdf(engine: &OntologyEngine) {
    let value: Value = serde_json::from_slice(
        &engine
            .query("SELECT ?o WHERE { <urn:s> <urn:p> ?o }", View::Closure)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(value["head"]["vars"], json!(["o"]));
    assert_eq!(
        value["results"]["bindings"],
        json!([
            {"o": {"type": "literal", "value": "01", "datatype": "http://www.w3.org/2001/XMLSchema#integer"}}
        ])
    );
    let value: Value = serde_json::from_slice(
        &engine
            .query(
                "ASK { GRAPH <urn:g> { <urn:s> <urn:p> ?o } }",
                View::Asserted,
            )
            .unwrap(),
    )
    .unwrap();
    assert_eq!(value["boolean"], true);
    assert_eq!(engine.pack().quad_count(), 4);
    assert_eq!(
        engine
            .pack()
            .union_triples(None, None, None, View::Asserted)
            .count(),
        3
    );
    assert!(engine.pack().term_id("_:f0n0").is_some());
    assert!(engine.pack().term_id("_:f1n0").is_some());
    assert!(engine.pack().term_id("\"bonjour\"@fr").is_some());
    let subject = engine.pack().term_id("<urn:s>").unwrap();
    let mut documents = std::collections::BTreeSet::new();
    for (row, _) in engine
        .pack()
        .matching(Some(subject), None, None, None, View::Asserted)
    {
        for id in engine.pack().sources(row).unwrap() {
            documents.insert(
                engine.pack().metadata().documents[*id as usize]
                    .document_id
                    .clone(),
            );
        }
    }
    assert_eq!(
        documents.into_iter().collect::<Vec<_>>(),
        ["first", "second"]
    );
}

#[test]
fn frozen_v4_bytes_remain_readable_and_reproducible() {
    let root = tempdir().unwrap();
    let bytes = frozen_bytes();
    assert_eq!(
        format!("{:x}", Sha256::digest(&bytes)),
        fixture()["pack_sha256"]
    );
    let old = root.path().join("old.pack");
    fs::write(&old, &bytes).unwrap();
    let loaded = OntologyEngine::load_pack(&old).unwrap();
    assert_rdf(&loaded);
    let saved = root.path().join("resaved.pack");
    loaded.save_pack(&saved).unwrap();
    assert_eq!(fs::read(saved).unwrap(), bytes);
    let sources = fixture()["inputs"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(index, input)| {
            let path = root.path().join(index.to_string());
            let rdf = input["rdf"].as_str().unwrap();
            fs::write(&path, rdf).unwrap();
            Source {
                path,
                document_id: input["document_id"].as_str().unwrap().into(),
                format: input["format"].as_str().unwrap().into(),
                expected_sha256: format!("{:x}", Sha256::digest(rdf.as_bytes())),
                base_iri: None,
            }
        })
        .collect::<Vec<_>>();
    let (built, _) = OntologyEngine::build(&sources, "no-rules-v1", &[]).unwrap();
    assert_rdf(&built);
    let rebuilt = root.path().join("rebuilt.pack");
    built.save_pack(&rebuilt).unwrap();
    assert_eq!(fs::read(rebuilt).unwrap(), bytes);
}

#[test]
fn public_descriptor_preserves_producer_and_checks_real_bytes() {
    let root = tempdir().unwrap();
    let path = root.path().join("fixture.pack");
    fs::write(&path, frozen_bytes()).unwrap();
    let expected = manifest();
    let described = artifact::describe_pack(&path, &fixture()["producer"]).unwrap();
    assert_eq!(serde_json::to_value(described).unwrap(), expected);
    assert_ne!(
        expected["compiler"]["kernel_sha256"],
        ontokiln::identity::kernel()["kernel_sha256"]
    );
    let loaded = OntologyEngine::load_pack_with_manifest(&path, &expected).unwrap();
    assert_rdf(&loaded);
    let mut envelope = expected.clone();
    envelope["contract_version"] = json!("publication-owned/v1");
    envelope["assets"] = json!({"caller-owned": true});
    envelope["pack"]["chunks"] = json!(["not interpreted by the public Pack contract"]);
    let projection = artifact::validate_manifest(&envelope).unwrap();
    assert_eq!(serde_json::to_value(projection).unwrap(), expected);
    assert_rdf(&OntologyEngine::load_pack_with_manifest(&path, &envelope).unwrap());
    assert_eq!(artifact::schema()["title"], artifact::CONTRACT);
    assert_eq!(artifact::schema()["properties"]["pack_version"]["const"], 4);
}

#[test]
fn malformed_or_incompatible_public_fields_are_rejected() {
    let original = manifest();
    for malformed in [Value::Null, json!([]), json!("not a manifest")] {
        assert!(artifact::validate_manifest(&malformed).is_err());
    }
    let changes = [
        ("/pack_version", json!(5)),
        ("/compiler/contract_version", json!("ontokiln-core/v3")),
        ("/compiler/pack_version", json!(3)),
        ("/compiler/source_revision", json!("floating-main")),
        ("/compiler/kernel_sha256", json!("bad")),
        ("/compiler/version", json!("")),
        ("/compiler/capabilities", json!([42])),
        ("/metadata/fixpoint_reached", json!(false)),
        ("/metadata/semantics", json!("changed/v1")),
        ("/metadata/profile_id", json!("")),
        ("/metadata/documents/0/sha256", json!("bad")),
        ("/pack/bytes", json!(0)),
        ("/pack/bytes", json!(true)),
        ("/pack/sha256", json!("bad")),
    ];
    for (pointer, value) in changes {
        let mut invalid = original.clone();
        *invalid.pointer_mut(pointer).unwrap() = value;
        assert!(
            format!("{:#}", artifact::validate_manifest(&invalid).unwrap_err())
                .contains("PACK_MANIFEST_INVALID"),
            "{pointer}"
        );
    }
    let mut invalid = original.clone();
    invalid["metadata"]["changed_default"] = json!(true);
    assert!(artifact::validate_manifest(&invalid).is_err());
    let mut invalid = original.clone();
    invalid["metadata"]["documents"][1]["document_id"] =
        invalid["metadata"]["documents"][0]["document_id"].clone();
    assert!(artifact::validate_manifest(&invalid).is_err());
}

#[test]
fn valid_inventory_cannot_be_combined_with_metadata_from_another_pack() {
    let root = tempdir().unwrap();
    let first = root.path().join("first.pack");
    let second = root.path().join("second.pack");
    fs::write(&first, frozen_bytes()).unwrap();
    let mut metadata = fixture()["metadata"].clone();
    metadata["documents"][0]["base_iri"] = Value::Null;
    let second_descriptor = write_raw_metadata(&second, &metadata);
    let first_descriptor = manifest();
    artifact::load_pack(&first, &first_descriptor).unwrap();
    artifact::load_pack(&second, &second_descriptor).unwrap();

    let mut mixed = first_descriptor;
    mixed["pack"] = second_descriptor["pack"].clone();
    artifact::validate_manifest(&mixed).unwrap();
    let err = artifact::load_pack(&second, &mixed).err().unwrap();
    assert_eq!(
        err.to_string(),
        "PACK_MANIFEST_MISMATCH|Pack metadata differ"
    );
}

#[test]
fn digest_length_metadata_and_checksums_are_verified_before_loading() {
    let root = tempdir().unwrap();
    let path = root.path().join("fixture.pack");
    let original = manifest();
    let bytes = frozen_bytes();
    fs::write(&path, &bytes).unwrap();
    for (pointer, value) in [
        ("/pack/bytes", json!(bytes.len() + 1)),
        ("/pack/sha256", json!("0".repeat(64))),
        ("/metadata/profile_id", json!("different-v1")),
        ("/metadata/documents/0/sha256", json!("a".repeat(64))),
    ] {
        let mut invalid = original.clone();
        *invalid.pointer_mut(pointer).unwrap() = value;
        let error = artifact::load_pack(&path, &invalid)
            .err()
            .expect("invalid artifact accepted");
        assert!(format!("{error:#}").contains("PACK_MANIFEST_MISMATCH"));
    }
    let mut corrupt = bytes;
    let last = corrupt.last_mut().unwrap();
    *last ^= 1;
    fs::write(&path, &corrupt).unwrap();
    let mut matched_inventory = original;
    matched_inventory["pack"]["sha256"] = json!(format!("{:x}", Sha256::digest(&corrupt)));
    let error = artifact::load_pack(&path, &matched_inventory)
        .err()
        .expect("corrupt Pack accepted");
    assert!(format!("{error:#}").contains("checksum mismatch"));
    let error = artifact::describe_pack(&path, &fixture()["producer"]).unwrap_err();
    assert!(format!("{error:#}").contains("PACK_MANIFEST_MISMATCH"));
}

#[test]
fn ordinary_loader_checks_semantics_and_completion_independently() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("candidate.pack");
    let mut future = fixture()["metadata"].clone();
    future["semantics"] = json!("rdf-dataset-union/v2");
    write_raw_metadata(&path, &future);
    assert!(OntologyEngine::load_pack(&path).is_err());

    // A structurally valid, asserted-only Pack may still be incomplete.
    let mut incomplete = fixture()["metadata"].clone();
    incomplete["fixpoint_reached"] = json!(false);
    write_raw_metadata(&path, &incomplete);
    assert!(ontokiln_pack::v4::PackV4::load(&path).is_ok());
    assert!(OntologyEngine::load_pack(&path).is_err());
}

#[test]
fn inspect_reports_the_digest_and_raw_pack_from_one_image() {
    let root = tempdir().unwrap();
    let path = root.path().join("current.pack");
    let original = frozen_bytes();
    fs::write(&path, &original).unwrap();
    let first = ontokiln::identity::inspect(&path).unwrap();
    let mut metadata = fixture()["metadata"].clone();
    metadata["documents"][0]["document_id"] = json!("replacement.ttl");
    let second = root.path().join("next.pack");
    let replaced = write_raw_metadata(&second, &metadata);
    fs::rename(&second, &path).unwrap();
    let last = ontokiln::identity::inspect(&path).unwrap();
    assert_eq!(first["pack_sha256"], fixture()["pack_sha256"]);
    assert_eq!(first["metadata"], fixture()["metadata"]);
    assert_eq!(last["pack_sha256"], replaced["pack"]["sha256"]);
    assert_eq!(last["metadata"], metadata);
    assert_ne!(first["pack_sha256"], last["pack_sha256"]);
    fs::write(&path, &original[1..]).unwrap();
    assert!(ontokiln::identity::inspect(&path).is_err());
}

#[test]
fn file_boundary_preserves_frozen_layout_inventory_and_raw_metadata() {
    use ontokiln_pack::v4::stream;
    let root = tempdir().unwrap();
    for total in [65535usize, 65536, 65537, 65552, 65553, 131_119] {
        let path = root.path().join(format!("{total}.pack"));
        let mut metadata = fixture()["metadata"].clone();
        metadata["documents"][0]["base_iri"] = Value::Null;
        write_raw_metadata(&path, &metadata);
        let pad = total - fs::metadata(&path).unwrap().len() as usize;
        metadata["profile_id"] = json!(format!(
            "{}{}",
            metadata["profile_id"].as_str().unwrap(),
            "x".repeat(pad)
        ));
        let expected = write_raw_metadata(&path, &metadata);
        assert_eq!(fs::metadata(&path).unwrap().len(), total as u64);
        assert_eq!(
            matches!(stream::open(&path).unwrap(), stream::Source::Inline(_)),
            total <= 65536
        );
        let loaded = OntologyEngine::load_pack_with_manifest(&path, &expected).unwrap();
        assert_rdf(&loaded);
        assert_rdf(&OntologyEngine::load_pack(&path).unwrap());
        assert_eq!(
            ontokiln::identity::inspect(&path).unwrap()["pack_sha256"],
            expected["pack"]["sha256"]
        );
        let desc = artifact::describe_pack(&path, &fixture()["producer"]).unwrap();
        assert_eq!(serde_json::to_value(desc).unwrap(), expected);
        for key in ["/pack/bytes", "/pack/sha256", "/metadata/profile_id"] {
            let mut wrong = expected.clone();
            *wrong.pointer_mut(key).unwrap() = match key {
                "/pack/bytes" => json!(total + 1),
                "/pack/sha256" => json!("a".repeat(64)),
                _ => json!("wrong"),
            };
            assert!(artifact::load_pack(&path, &wrong).is_err());
        }
        // Extend only the profile in the legacy writer's bytes. Keep its
        // field order and omitted base_iri, independently of the reader.
        let saved = root.path().join(format!("out-{total}.pack"));
        let mut reference = frozen_bytes();
        let id = b"no-rules-v1";
        let end = reference.windows(id.len()).position(|w| w == id).unwrap() + id.len();
        reference.splice(end..end, std::iter::repeat_n(b'x', pad));
        for at in [12, 84] {
            let slot = &mut reference[at..at + 8];
            let len = u64::from_le_bytes(slot.try_into().unwrap()) + pad as u64;
            slot.copy_from_slice(&len.to_le_bytes());
        }
        let digest = Sha256::digest(&reference[52..]);
        reference[20..52].copy_from_slice(&digest);
        loaded.save_pack(&saved).unwrap();
        assert!(loaded.save_pack(&saved).is_err());
        assert!(fs::read(&saved).unwrap() == reference, "file size {total}");
        let mut bad = fs::read(&path).unwrap();
        bad[95] ^= 1;
        fs::write(&path, bad).unwrap();
        assert!(OntologyEngine::load_pack(&path).is_err());
        assert!(artifact::load_pack(&path, &expected).is_err());
    }
}

#[test]
fn wide_dictionary_streams_terms_and_preserves_the_v4_offsets() {
    use ontokiln_pack::v4::{Metadata, PackV4};
    let dir = tempdir().unwrap();
    let terms = vec![format!("\"{}\"", "é".repeat(40_000)), "<urn:z>".into()];
    let pack = PackV4::from_statements(terms.clone(), vec![], Metadata::new("wide", true)).unwrap();
    let path = dir.path().join("wide.pack");
    pack.save(&path).unwrap();
    let file = fs::read(&path).unwrap();
    let expected: Vec<_> = terms.iter().flat_map(|term| term.bytes()).collect();
    let offsets = [0, terms[0].len() as u64, expected.len() as u64];
    let expected_offsets: Vec<_> = offsets.into_iter().flat_map(u64::to_le_bytes).collect();
    const OFFSET_START: usize = 52 + 5 * 8;
    let end = OFFSET_START + expected_offsets.len();
    assert_eq!(&file[OFFSET_START..end], expected_offsets);
    assert_eq!(&file[end..end + expected.len()], expected);
    assert_eq!(PackV4::load(&path).unwrap().terms(), terms);
    assert_eq!(PackV4::from_bytes(&file).unwrap().terms(), terms);

    // Both readers must reject a checksummed dictionary split inside UTF-8.
    let mut split = file;
    split[OFFSET_START + 8..OFFSET_START + 16].copy_from_slice(&2u64.to_le_bytes());
    let digest = Sha256::digest(&split[52..]);
    split[20..52].copy_from_slice(&digest);
    fs::write(&path, &split).unwrap();
    assert!(PackV4::load(&path).is_err());
    assert!(PackV4::from_bytes(&split).is_err());
}
