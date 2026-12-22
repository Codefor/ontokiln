//! Synthetic, low-dictionary-cardinality reader workload. No materialization benchmark.
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::OntologyEngine;
use ontokiln_compiler::v4::Source;
use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf};

#[derive(Parser)]
struct Args {
    #[arg(long)]
    pack: PathBuf,
    #[arg(long, default_value_t = 12_460_000)]
    facts: usize,
    /// Each unrelated slot links to 100 different evidence nodes.
    #[arg(long, default_value_t = 19_830)]
    slots: usize,
}

fn main() -> Result<()> {
    let args = Args::parse();
    write_fixture(&args.pack, args.facts, args.slots)
}

pub fn write_fixture(path: &std::path::Path, facts: usize, slots: usize) -> Result<()> {
    let mut sources = vec![];
    for file in ["graph.ttl", "sources.ttl"] {
        let path = PathBuf::from("tests/fixtures/bound_slot").join(file);
        sources.push(Source {
            expected_sha256: format!("{:x}", Sha256::digest(fs::read(&path)?)),
            path,
            format: "turtle".into(),
            document_id: file.into(),
            base_iri: None,
        });
    }
    let (engine, _) = OntologyEngine::build(&sources, "no-rules-v1", &[])?;
    let seed = engine.pack();
    let base = seed.quad_count();
    let n = slots;
    ensure!(
        (100..=1_000_000).contains(&n) && (base + 104 * n..=100_000_000).contains(&facts),
        "invalid fixture size"
    );
    let rules = n.min(17_000);
    let padding = facts
        .checked_sub(base + 104 * n + 2 * rules)
        .ok_or_else(|| anyhow::anyhow!("not enough facts for rule edges"))?;
    let mut terms = seed.terms().to_vec();
    terms.extend([
        "<urn:example:expression>".to_owned(),
        "<urn:example:governedBy>".to_owned(),
    ]);
    terms.sort();
    let get = |name: &str| terms.binary_search_by(|x| x.as_str().cmp(name)).unwrap() as u32;
    let expression = get("<urn:example:expression>");
    let governed = get("<urn:example:governedBy>");
    let remap = seed.terms().iter().map(|t| get(t)).collect::<Vec<_>>();
    let rdf_type = get("<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>");
    let edge = get("<urn:example:hasEvidence>");
    let status = get("<urn:example:status>");
    let revision = get("<urn:example:revision>");
    let slot = get("<urn:example:Slot>");
    let evidence = get("<urn:example:Evidence>");
    let confirmed = get("\"confirmed\"");
    let rev = get("\"rev1\"");
    let noise = terms.len() as u32;
    terms.push("<urn:zz:noise>".into());
    let first = noise + 1;
    let extra = 2 * n + rules + padding.div_ceil(100);
    terms.extend((0..extra).map(|i| format!("<urn:zz:row{i:08}>")));
    let mut initial = seed.statements();
    let rows = (0..facts).map(|i| {
        if i < base {
            let mut row = initial.next().unwrap();
            for id in &mut row.quad[1..] {
                *id = remap[*id as usize];
            }
            return row;
        }
        let i = i - base;
        let [s, p, o] = if i < 3 * n {
            let s = first + (i / 3) as u32;
            match i % 3 {
                0 => [s, rdf_type, evidence],
                1 => [s, revision, rev],
                _ => [s, status, confirmed],
            }
        } else if i < 104 * n + rules {
            let j = i - 3 * n;
            let (index, offset) = if j < 102 * rules {
                (j / 102, j % 102)
            } else {
                let rest = j - 102 * rules;
                (rules + rest / 101, rest % 101)
            };
            let s = first + (n + index) as u32;
            if offset == 0 {
                [s, rdf_type, slot]
            } else if index < rules && offset == 1 {
                [s, governed, first + (2 * n + index) as u32]
            } else {
                let pos = offset - 1 - usize::from(index < rules);
                [s, edge, first + (index % (n - 99) + pos) as u32]
            }
        } else if i < 104 * n + 2 * rules {
            [
                first + (2 * n + i - 104 * n - rules) as u32,
                expression,
                rev,
            ]
        } else {
            let j = i - 104 * n - 2 * rules;
            [
                first + (2 * n + rules + j / 100) as u32,
                noise,
                first + (j % 100) as u32,
            ]
        };
        Statement {
            quad: [DEFAULT_GRAPH, s, p, o],
            asserted: true,
            sources: vec![],
        }
    });
    // The additional rows have no document claims. Do not reuse the seed digests.
    let mut metadata = Metadata::new("no-rules-v1", true);
    metadata.documents = seed.metadata().documents.clone();
    let pack = PackV4::from_sorted_statements(terms, rows, metadata)?;
    ensure!(pack.quad_count() == facts, "unexpected deduplication");
    pack.save(path)
}
