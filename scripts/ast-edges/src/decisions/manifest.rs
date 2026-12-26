//! Pin public fields, adapter arguments, error propagation and the publication
//! step. Lower the admission predicates independently of the P9 binding proof.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let pack=syn::parse_file(&std::fs::read_to_string("crates/pack/src/v4.rs").unwrap()).unwrap();
    let format=unique(pack.items.iter().filter_map(|i|match i {
        syn::Item::Const(c) if c.ident=="FORMAT_VERSION"=>Some(&*c.expr), _=>None
    }),"Pack version");
    assert_eq!(*format,parse_quote!(4));
    let file="src/artifact.rs";
    let validate=body(file,"validate_manifest");
    let site=Sites::new(&validate);
    let inventory=site.ensure("PACK_MANIFEST_INVALID|invalid Pack inventory");
    let meta=site.ensure("PACK_MANIFEST_INVALID|unsupported or incomplete metadata");
    let document=site.ensure("PACK_MANIFEST_INVALID|invalid source document");
    let version=site.ensure("PACK_MANIFEST_INVALID|unsupported Pack descriptor version");
    assert_eq!(validate,parse_quote!({
        let manifest: PackManifest=serde_json::from_value(json!({
            "pack_version":value["pack_version"],"compiler":value["compiler"],"metadata":value["metadata"],
            "pack":{"sha256":value["pack"]["sha256"],"bytes":value["pack"]["bytes"]}
        })).context("PACK_MANIFEST_INVALID")?;
        ensure!(#version,"PACK_MANIFEST_INVALID|unsupported Pack descriptor version");
        validate_compiler(&manifest.compiler)?;
        ensure!(#inventory,"PACK_MANIFEST_INVALID|invalid Pack inventory");
        let metadata:Metadata=serde_json::from_value(manifest.metadata.clone())
            .context("PACK_MANIFEST_INVALID|invalid metadata")?;
        ensure!(#meta,"PACK_MANIFEST_INVALID|unsupported or incomplete metadata");
        let mut document_ids=HashSet::new();
        for (document,value) in metadata.documents.iter().zip(
            manifest.metadata["documents"].as_array().context("PACK_MANIFEST_INVALID")?,
        ) {
            ensure!(#document,"PACK_MANIFEST_INVALID|invalid source document");
        }
        Ok(manifest)
    }));
    emit("version (v : Nat)",version,&[
        (parse_quote!(manifest.pack_version),"v"),(parse_quote!(FORMAT_VERSION),"4")]);
    emit("doc (id fmt : String) (seen : List String) (hashOK keys : Bool)",document,&[
        (parse_quote!(document.document_id.is_empty()),"decide (id = \"\")"),
        (parse_quote!(document_ids.insert(&document.document_id)),"decide (id ∉ seen)"),
        (parse_quote!(document.format.is_empty()),"decide (fmt = \"\")"),
        (parse_quote!(hex(&document.sha256,64)),"hashOK"),
        (parse_quote!(value.as_object().is_some_and(|fields| fields.keys().all(|key| matches!(
            key.as_str(), "document_id" | "sha256" | "format" | "base_iri"
        )))),"keys")]);
    let compiler=body(file,"validate_compiler");
    let sites=Sites::new(&compiler);
    let check=sites.ensure("PACK_MANIFEST_INVALID|invalid compiler identity");
    assert_eq!(compiler,parse_quote!({
        ensure!(#check,"PACK_MANIFEST_INVALID|invalid compiler identity");
        if let Some(capabilities)=compiler.get("capabilities") {
            ensure!(capabilities.as_array().is_some_and(|items|items.iter().all(Value::is_string)),
                "PACK_MANIFEST_INVALID|invalid compiler capabilities");
        }
        Ok(())
    }));
    emit("compiler (obj : Bool) (api : String) (v : Option Nat) (name revision kernel : Bool)",check,&[
        (parse_quote!(compiler.is_object()),"obj"),
        (parse_quote!(compiler["contract_version"]),"api"),
        (parse_quote!(compiler["pack_version"].as_u64()),"v"),
        (parse_quote!(Some(u64::from(FORMAT_VERSION))),"some 4"),
        (parse_quote!(compiler["version"].as_str().is_some_and(|s|!s.is_empty())),"name"),
        (parse_quote!(compiler["source_revision"].as_str().is_some_and(|s|hex(s,40))),"revision"),
        (parse_quote!(compiler["kernel_sha256"].as_str().is_some_and(|s|hex(s,64))),"kernel")]);

    fixed(file, "describe_pack", r##"{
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
}"##);
    fixed(file, "load_pack", r##"{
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
}"##);
    assert_eq!(body(file,"PackFormat::digest"),parse_quote!({format!("{:x}",Sha256::digest(bytes))}));
    assert_eq!(body(file,"PackFormat::same_digest"),parse_quote!({actual==expected}));
    assert_eq!(body("crates/pack/src/v4.rs","PackV4::from_bytes_with_metadata"),parse_quote!({
        let (pack,metadata)=Self::decode(bytes)?;
        Ok((pack,serde_json::from_slice(metadata)?))
    }));
    assert_eq!(body("src/engine.rs","OntologyEngine::load_pack_with_manifest"),parse_quote!({
        publication::publish(crate::artifact::load_pack(path,manifest))
    }));
    assert_eq!(body("src/engine.rs","OntologyEngine::marked"),parse_quote!({pack.metadata().fixpoint_reached}));
    let bind=body("src/artifact/binding.rs","bind");
    let guards=Sites::new(&bind);
    let reject=guards.condition(parse_quote!({return ArtifactBinding::InventoryMismatch;}));
    assert_eq!(bind,parse_quote!({
        if #reject {return ArtifactBinding::InventoryMismatch;}
        match F::decode(snapshot) {
            Err(error)=>ArtifactBinding::DecodeFailed(error),
            Ok((pack,metadata))=>{
                if F::same_metadata(&metadata,expected_metadata) {
                    ArtifactBinding::Bound(pack)
                } else {
                    ArtifactBinding::MetadataMismatch
                }
            }
        }
    }));
    emit("mismatch (observed expected : Nat) (sameDigest : Bool)",reject,&[
        (parse_quote!(snapshot.len()),"observed"),(parse_quote!(expected_len),"expected"),
        (parse_quote!(F::same_digest(&F::digest(snapshot),expected_digest)),"sameDigest")]);
    println!("def publish {{P M : Type}} [DecidableEq M]
    (observed expected : Nat) (sameDigest : Bool) (decode : Option (P × M))
    (raw : M) (marked : P → Bool) : Option P :=
  if mismatch observed expected sameDigest then none else
    decode.bind fun pair => if pair.2 = raw then
      if marked pair.1 then some pair.1 else none
    else none");
}
