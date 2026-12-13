//! Replay the independent RDF reference through public APIs without Lean at runtime.
//! Compare bags by sorting, never by collecting actual results into a set.
use ontokiln::engine::OntologyEngine;
use ontokiln_compiler::{v4::Source, v4_materialize::Rule};
use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement, View};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};
use tempfile::tempdir;

const VECTORS: &str = include_str!("fixtures/rdf-reference.tsv");

fn source(dir: &Path, name: &str, rdf: &str) -> Source {
    let path = dir.join(name);
    fs::write(&path, rdf).unwrap();
    Source {
        path,
        document_id: name.into(),
        format: "trig".into(),
        expected_sha256: format!("{:x}", Sha256::digest(rdf)),
        base_iri: None,
    }
}

#[test]
fn rdf_role_matrix_matches_lean() {
    let expected = VECTORS
        .lines()
        .next()
        .unwrap()
        .strip_prefix("roles\t")
        .unwrap();
    // IRI, blank node, literal and triple term, in the order used by RdfVectors.
    let terms = ["<urn:i>", "_:n", "\"x\"", "<<( <urn:s> <urn:p> <urn:o> )>>"]
        .map(|s| s.parse::<oxrdf::Term>().unwrap().to_string());
    let mut dictionary = terms.to_vec();
    dictionary.sort();
    let ids = terms.map(|t| dictionary.binary_search(&t).unwrap() as u32);
    let mut actual = String::new();
    for g in std::iter::once(DEFAULT_GRAPH).chain(ids) {
        for s in ids {
            for p in ids {
                for o in ids {
                    let statement = Statement {
                        quad: [g, s, p, o],
                        asserted: true,
                        sources: vec![],
                    };
                    let result = PackV4::from_statements(
                        dictionary.clone(),
                        vec![statement],
                        Metadata::new("no-rules-v1", true),
                    );
                    actual.push(if result.is_ok() { '1' } else { '0' });
                }
            }
        }
    }
    assert_eq!(actual.len(), 320);
    assert_eq!(actual, expected);
}

#[test]
fn rdf_identity_matches_lean() {
    let mut count = 0;
    for line in VECTORS.lines().filter(|l| l.starts_with("pair\t")) {
        let fields: Vec<_> = line.split('\t').collect();
        let ["pair", split, left, right, equal] = fields.as_slice() else {
            panic!("{line}")
        };
        let root = tempdir().unwrap();
        let triple = |term: &str| format!("<urn:s> <urn:p> {term} .\n");
        let inputs = match *split {
            "0" => vec![source(root.path(), "A", &(triple(left) + &triple(right)))],
            "1" => vec![
                source(root.path(), "A", &triple(left)),
                source(root.path(), "B", &triple(right)),
            ],
            _ => panic!("{line}"),
        };
        let engine = OntologyEngine::build(&inputs, "no-rules-v1", &[])
            .unwrap()
            .0;
        let path = root.path().join("identity.pack");
        engine.save_pack(&path).unwrap();
        let loaded = OntologyEngine::load_pack(&path).unwrap();
        for e in [&engine, &loaded] {
            let n = if *equal == "1" { 1 } else { 2 };
            assert_eq!(e.pack().quad_count(), n, "{line}");
            assert_eq!(
                e.pack()
                    .union_triples(None, None, None, View::Asserted)
                    .count(),
                n,
                "{line}"
            );
            if *split == "1" && n == 1 {
                assert_eq!(e.pack().sources(0).unwrap(), &[0, 1], "{line}");
            }
        }
        count += 1;
    }
    assert_eq!(count, 13);
}

// D is the physical default graph. Only G has a name, <urn:g>.
fn inputs(dir: &Path, mask: usize) -> [Source; 2] {
    let mut a = String::new();
    let mut b = String::new();
    for (i, code) in ["Dpa", "Dpb", "Gpa", "Gpb", "Dqa", "Gqa"]
        .iter()
        .enumerate()
    {
        if mask & (1 << i) == 0 {
            continue;
        }
        let p = &code[1..2];
        let o = &code[2..3];
        let mut row = format!("<urn:s> <urn:{p}> <urn:{o}> .\n");
        if code.starts_with('G') {
            row = format!("<urn:g> {{ {row} }}\n");
        }
        a.push_str(&row);
        a.push_str(&row);
        if o == "a" {
            b.push_str(&row);
        }
    }
    [source(dir, "A", &a), source(dir, "B", &b)]
}

fn rules() -> Vec<Rule> {
    let atom = |code: &str| {
        let mut row = vec![
            "<urn:s>".into(),
            format!("<urn:{}>", &code[1..]),
            "?x".into(),
        ];
        if code.starts_with('G') {
            row.insert(0, "<urn:g>".into());
        }
        row
    };
    let rule = |id: &str, head, body: &[&str]| Rule {
        rule_id: id.into(),
        head: atom(head),
        body: body.iter().map(|v| atom(v)).collect(),
        filters: vec![],
    };
    vec![
        rule("cycle", "Gq", &["Gr"]),
        rule("forward", "Gr", &["Gq"]),
        rule("copy", "Gq", &["Dr"]),
        rule("join", "Dr", &["Dq", "Gp"]),
        rule("seed", "Dq", &["Dp"]),
    ]
}

fn cell(mut rows: Vec<String>) -> String {
    if rows.is_empty() {
        return "-".into();
    }
    rows.sort();
    rows.join(",")
}

fn code(pack: &PackV4, [g, s, p, o]: [u32; 4]) -> String {
    assert_eq!(pack.term(s), Some("<urn:s>"));
    let graph = if g == DEFAULT_GRAPH {
        "D"
    } else {
        assert_eq!(pack.term(g), Some("<urn:g>"));
        "G"
    };
    let name = |id| {
        pack.term(id)
            .unwrap()
            .strip_prefix("<urn:")
            .unwrap()
            .strip_suffix('>')
            .unwrap()
    };
    format!("{graph}{}{}", name(p), name(o))
}

fn query(engine: &OntologyEngine, v: View, q: &str) -> Vec<Value> {
    let bytes = engine.query(q, v).unwrap();
    let answer: Value = serde_json::from_slice(&bytes).unwrap();
    answer["results"]["bindings"].as_array().unwrap().clone()
}

fn check_view(engine: &OntologyEngine, v: View, expected: &[&str], mask: usize) {
    let pack = engine.pack();
    let physical = pack
        .matching(None, None, None, None, v)
        .map(|(_, q)| code(pack, q))
        .collect();
    assert_eq!(cell(physical), expected[0], "physical {mask} {v:?}");
    let union = pack
        .union_triples(None, None, None, v)
        .map(|[s, p, o]| code(pack, [DEFAULT_GRAPH, s, p, o])[1..].to_owned())
        .collect();
    assert_eq!(cell(union), expected[1], "union {mask} {v:?}");

    for (q, named) in [
        ("SELECT ?s ?p ?o WHERE { ?s ?p ?o }", false),
        ("SELECT ?g ?s ?p ?o WHERE { GRAPH ?g { ?s ?p ?o } }", true),
    ] {
        let mut rows = Vec::new();
        for row in query(engine, v, q) {
            let term = |key: &str| {
                assert_eq!(row[key]["type"], "uri");
                row[key]["value"]
                    .as_str()
                    .unwrap()
                    .strip_prefix("urn:")
                    .unwrap()
            };
            assert_eq!(term("s"), "s");
            let graph = if named {
                assert_eq!(term("g"), "g");
                "G"
            } else {
                ""
            };
            rows.push(format!("{graph}{}{}", term("p"), term("o")));
        }
        let want = if named {
            cell(
                expected[0]
                    .split(',')
                    .filter(|c| c.starts_with('G'))
                    .map(str::to_string)
                    .collect(),
            )
        } else {
            expected[1].to_owned()
        };
        assert_eq!(cell(rows), want, "query {mask} {v:?} {q}");
    }
    for (modifier, n) in [("", expected[2]), ("DISTINCT", expected[3])] {
        let q = format!("SELECT {modifier} ?s WHERE {{ ?s <urn:q> ?o }}");
        let row = json!({"s":{"type":"uri","value":"urn:s"}});
        assert_eq!(
            query(engine, v, &q),
            vec![row; n.parse().unwrap()],
            "bag {mask} {v:?} {q}"
        );
    }
}

#[test]
fn rdf_views_match_lean_before_and_after_delivery() {
    let program = rules();
    let mut count = 0;
    for line in VECTORS.lines().filter(|l| l.starts_with("graph\t")) {
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), 16);
        let mask: usize = fields[1].parse().unwrap();
        assert_eq!(mask, count);
        let dir = tempdir().unwrap();
        let data = inputs(dir.path(), mask);
        let shape = source(
            dir.path(),
            "shape",
            r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:Shape> a sh:PropertyShape; sh:targetNode <urn:s>; sh:path <urn:q>; sh:minCount 2 .
        "#,
        );
        let (engine, _) = OntologyEngine::build(&data, "datalog-v1", &program).unwrap();
        let path = dir.path().join("case.pack");
        engine.save_pack(&path).unwrap();
        let loaded = OntologyEngine::load_pack(&path).unwrap();
        for e in [&engine, &loaded] {
            let pack = e.pack();
            let origins = pack
                .statements()
                .map(|row| {
                    let mut names = row
                        .sources
                        .iter()
                        .map(|i| pack.metadata().documents[*i as usize].document_id.as_str())
                        .collect::<Vec<_>>();
                    names.sort();
                    assert_eq!(row.asserted, !names.is_empty());
                    format!("{}:{}", code(pack, row.quad), names.join(""))
                })
                .collect();
            assert_eq!(cell(origins), fields[2], "sources {mask}");
            for (v, want) in [View::Asserted, View::Inferred, View::Closure]
                .into_iter()
                .zip(fields[3..15].chunks_exact(4))
            {
                check_view(e, v, want, mask);
            }
            let report = e
                .validate_shape_sources(std::slice::from_ref(&shape), None, None, 64)
                .unwrap();
            assert_eq!(report["report"]["target_count"], 1, "target {mask}");
            assert_eq!(report["conforms"], fields[15] == "1", "minCount {mask}");
            assert_eq!(
                report["violations"],
                u64::from(fields[15] == "0"),
                "violations {mask}"
            );
        }
        count += 1;
    }
    assert_eq!(count, 64);
}

#[test]
fn saved_sections_match_independent_v4_bytes() {
    let mut masks = Vec::new();
    for case in include_str!("fixtures/rdf-wire.tsv").lines() {
        let (mask, expected) = case.split_once('\t').unwrap();
        let mask = mask.parse::<usize>().unwrap();
        masks.push(mask);
        let expected: Vec<u8> = expected.split(',').map(|s| s.parse().unwrap()).collect();
        let dir = tempdir().unwrap();
        let (engine, _) =
            OntologyEngine::build(&inputs(dir.path(), mask), "datalog-v1", &rules()).unwrap();
        let path = dir.path().join("wire.pack");
        engine.save_pack(&path).unwrap();
        let bytes = fs::read(&path).unwrap();
        let body = &bytes[52..];
        assert_eq!(&bytes[..8], b"ONTOKILN");
        assert_eq!(&bytes[8..12], &4_u32.to_le_bytes());
        assert_eq!(&bytes[12..20], &(body.len() as u64).to_le_bytes());
        assert_eq!(&bytes[20..52], &Sha256::digest(body)[..]);
        let metadata = serde_json::to_vec(engine.pack().metadata()).unwrap();
        assert_eq!(&body[32..40], &(metadata.len() as u64).to_le_bytes());
        let mut fields = body.strip_suffix(metadata.as_slice()).unwrap().to_vec();
        // The Lean fixture uses an empty metadata payload. Check its actual
        // length and bytes above, then compare every non-JSON field.
        fields[32..40].fill(0);
        assert_eq!(fields, expected, "mask {mask}");
    }
    assert_eq!(masks, [0, 1, 3, 13, 43, 63]);
}

#[path = "reference/kernel.rs"]
mod kernel;
