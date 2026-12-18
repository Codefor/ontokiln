//! Copy this file unchanged into each checkout. Run `sdk_replay write PATH`
//! with each producer and `sdk_replay read PATH` with each consumer.
use anyhow::{Result, ensure};
use ontokiln::engine::{DerivedOptions, OntologyEngine};
use ontokiln_compiler::Source;
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};
use tempfile::tempdir;

const DATA: &str = r#"@prefix : <urn:> .
:a :edge :b, :c ; a :Dog .
:b :edge :d ; :name "B"@fr .
:c :name "B"@fr .
:Dog <http://www.w3.org/2000/01/rdf-schema#subClassOf> :Animal .
:g { :a :edge :b . }
"#;
fn check(engine: &OntologyEngine) -> Result<()> {
    let results = |bytes: Vec<u8>| serde_json::from_slice::<Value>(&bytes);
    let text = "SELECT ?label ?missing WHERE {
        ?start <urn:edge>+ ?node
        LATERAL { OPTIONAL { ?node <urn:name> ?label } }
        OPTIONAL { ?node <urn:absent> ?missing }
    } ORDER BY ?node";
    let rows = results(engine.query_bound(
        text,
        View::Asserted,
        &Default::default(),
        &[("start".into(), "<urn:a>".into())].into(),
        &[],
    )?)?;
    let label = json!({"label":{"type":"literal","value":"B","xml:lang":"fr"}});
    ensure!(
        rows["head"]["vars"] == json!(["label", "missing"])
            && rows["results"]["bindings"] == json!([label, label, {}]),
        "bound path results: {rows}"
    );
    for (view, expected) in [
        (View::Asserted, false),
        (View::Inferred, true),
        (View::Closure, true),
    ] {
        let answer = results(engine.query("ASK { <urn:a> a <urn:Animal> }", view)?)?;
        ensure!(answer["boolean"] == expected, "incorrect view");
    }
    let read = "ASK { <urn:a> <urn:temp> <urn:b> }";
    let copy = "CONSTRUCT { ?s <urn:temp> ?o } WHERE { GRAPH <urn:g> { ?s <urn:edge> ?o } }";
    let response = engine.query_with_derived(
        read,
        View::Closure,
        &Default::default(),
        &Default::default(),
        &[],
        DerivedOptions {
            queries: &[copy.into()],
            max_derived_facts: 1,
            max_intermediate_rows: 1,
        },
    )?;
    ensure!(
        results(response)?["boolean"] == true
            && results(engine.query(read, View::Closure)?)?["boolean"] == false,
        "invalid Overlay lifetime"
    );
    let shape = "@prefix sh:<http://www.w3.org/ns/shacl#> .
       <urn:S> a sh:NodeShape ; sh:targetClass <urn:Animal> ; sh:property <urn:P> .
       <urn:P> sh:path <urn:edge> ; sh:minCount 3 .";
    let temp = tempdir()?;
    let file = temp.path().join("rules.ttl");
    fs::write(&file, shape)?;
    let report = engine.validate_shape_sources(
        &[Source {
            document_id: "rules.ttl".into(),
            path: file,
            format: "turtle".into(),
            expected_sha256: format!("{:x}", Sha256::digest(shape)),
            base_iri: None,
        }],
        None,
        None,
        64,
    )?;
    ensure!(
        report["violations"] == 1 && report["report"]["target_count"] == 1,
        "invalid SHACL report: {report}"
    );
    Ok(())
}

fn run(mode: &str, path: &Path) -> Result<()> {
    if mode == "write" {
        let dir = tempdir()?;
        let data = dir.path().join("graph.trig");
        fs::write(&data, DATA)?;
        let source = Source {
            document_id: "graph.trig".into(),
            path: data,
            format: "trig".into(),
            expected_sha256: format!("{:x}", Sha256::digest(DATA)),
            base_iri: None,
        };
        let (engine, _) = OntologyEngine::build(&[source], "rdfs-supported-v1", &[])?;
        check(&engine)?;
        engine.save_pack(path)?;
    } else {
        ensure!(mode == "read", "expected write or read");
    }
    check(&OntologyEngine::load_pack(path)?)?;
    println!("{:x}", Sha256::digest(fs::read(path)?));
    Ok(())
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    ensure!(args.len() == 3, "usage: sdk_replay write|read PACK");
    run(&args[1], Path::new(&args[2]))
}
