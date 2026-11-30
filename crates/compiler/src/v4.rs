//! Explicit RDF compilation into the immutable in-memory Pack v4.
//!
//! This entry point has no rule materialization. It is deliberately restricted
//! to the no-rules profile until the Full rule semantics are migrated, so an
//! incomplete reasoned snapshot is never silently published as a complete one.
use anyhow::{Context, Result, ensure};
use ontokiln_pack::v4::{DEFAULT_GRAPH, Document, Metadata, PackV4, Statement};
use oxrdf::{BlankNode, GraphName, NamedOrBlankNode, Term};
use oxrdfio::{RdfFormat, RdfParser};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::fs::{self, File};
use std::io::{BufReader, Read};
use std::path::PathBuf;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Source {
    pub path: PathBuf,
    pub document_id: String,
    pub format: String,
    pub expected_sha256: String,
    #[serde(default)]
    pub base_iri: Option<String>,
}

struct HashReader<R> {
    reader: R,
    hash: Sha256,
}
impl<R: Read> Read for HashReader<R> {
    fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
        let bytes = self.reader.read(buffer)?;
        self.hash.update(&buffer[..bytes]);
        Ok(bytes)
    }
}

struct ParsedSource {
    document: Document,
    terms: HashMap<Term, u32>,
    quads: Vec<[u32; 4]>,
}

fn intern(terms: &mut HashMap<Term, u32>, term: Term) -> Result<u32> {
    let next = terms.len();
    match terms.entry(term) {
        std::collections::hash_map::Entry::Occupied(entry) => Ok(*entry.get()),
        std::collections::hash_map::Entry::Vacant(entry) => {
            ensure!(next < u32::MAX as usize, "Pack v4 term ID space exhausted");
            Ok(*entry.insert(u32::try_from(next)?))
        }
    }
}

fn parse_source(source: &Source, document: usize) -> Result<ParsedSource> {
    let mut terms = HashMap::new();
    let mut quads = Vec::new();
    ensure!(
        source.expected_sha256.len() == 64
            && source
                .expected_sha256
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
        "invalid expected source SHA-256"
    );
    let metadata = fs::symlink_metadata(&source.path)
        .with_context(|| format!("source {}", source.path.display()))?;
    ensure!(
        metadata.file_type().is_file(),
        "source must be a regular non-symlink file"
    );
    let format = match source.format.as_str() {
        "turtle" => RdfFormat::Turtle,
        "ntriples" => RdfFormat::NTriples,
        "trig" => RdfFormat::TriG,
        "nquads" => RdfFormat::NQuads,
        _ => anyhow::bail!("unsupported RDF source format"),
    };
    let file = File::open(&source.path)?;
    let mut hash = HashReader {
        reader: file,
        hash: Sha256::new(),
    };
    let mut parser = RdfParser::from_format(format);
    if let Some(base) = &source.base_iri {
        parser = parser.with_base_iri(base)?;
    } else if matches!(format, RdfFormat::Turtle | RdfFormat::TriG) {
        let base = url::Url::from_file_path(&source.path.canonicalize()?)
            .map_err(|_| anyhow::anyhow!("invalid RDF source file URL"))?;
        parser = parser.with_base_iri(base.as_str())?;
    }
    let mut blanks = HashMap::<BlankNode, BlankNode>::new();
    let mut scope = |blank: BlankNode| {
        let next = blanks.len();
        let scoped = blanks
            .entry(blank)
            .or_insert_with(|| BlankNode::new_unchecked(format!("f{document}n{next}")));
        Term::BlankNode(scoped.clone())
    };
    for quad in parser.for_reader(BufReader::new(&mut hash)) {
        let quad = quad.with_context(|| format!("parse RDF document {}", source.document_id))?;
        let graph = match quad.graph_name {
            GraphName::DefaultGraph => None,
            GraphName::NamedNode(name) => Some(Term::NamedNode(name)),
            GraphName::BlankNode(blank) => Some(scope(blank)),
        };
        let subject = match quad.subject {
            NamedOrBlankNode::NamedNode(name) => Term::NamedNode(name),
            NamedOrBlankNode::BlankNode(blank) => scope(blank),
        };
        let predicate = Term::NamedNode(quad.predicate);
        let object = match quad.object {
            Term::BlankNode(blank) => scope(blank),
            other => other,
        };
        quads.push([
            graph
                .map(|value| intern(&mut terms, value))
                .transpose()?
                .unwrap_or(DEFAULT_GRAPH),
            intern(&mut terms, subject)?,
            intern(&mut terms, predicate)?,
            intern(&mut terms, object)?,
        ]);
    }
    let actual = format!("{:x}", hash.hash.finalize());
    ensure!(
        actual == source.expected_sha256,
        "RDF source SHA-256 mismatch: {}",
        source.document_id
    );
    Ok(ParsedSource {
        document: Document {
            document_id: source.document_id.clone(),
            sha256: actual,
            format: source.format.clone(),
            base_iri: source.base_iri.clone(),
        },
        terms,
        quads,
    })
}

pub fn compile_sources(sources: &[Source]) -> Result<PackV4> {
    ensure!(!sources.is_empty(), "no RDF sources supplied");
    let mut seen = BTreeSet::new();
    let source_count = sources
        .iter()
        .take_while(|source| {
            !source.document_id.is_empty() && seen.insert(source.document_id.as_str())
        })
        .count();
    let parsed = if source_count == 1 {
        vec![parse_source(&sources[0], 0)]
    } else {
        sources[..source_count]
            .par_iter()
            .enumerate()
            .map(|(document, source)| parse_source(source, document))
            .collect::<Vec<_>>()
    };
    // Preserve Source-order errors even when documents finish out of order.
    let mut parsed_sources = parsed.into_iter().collect::<Result<Vec<_>>>()?;
    ensure!(
        source_count == sources.len(),
        "duplicate or empty source document ID"
    );
    let mut mappings = parsed_sources
        .iter()
        .map(|parsed| vec![DEFAULT_GRAPH; parsed.terms.len()])
        .collect::<Vec<_>>();
    let mut words = parsed_sources
        .iter_mut()
        .enumerate()
        .flat_map(|(document, parsed)| {
            std::mem::take(&mut parsed.terms)
                .into_iter()
                .map(move |(term, local)| (term.to_string(), document, local))
        })
        .collect::<Vec<_>>();
    words.par_sort_unstable_by(|left, right| left.0.cmp(&right.0));
    let mut vocabulary = Vec::new();
    for (term, document, local) in words {
        if vocabulary.last() != Some(&term) {
            ensure!(
                vocabulary.len() < u32::MAX as usize,
                "Pack v4 term ID space exhausted"
            );
            vocabulary.push(term);
        }
        mappings[document][local as usize] = u32::try_from(vocabulary.len() - 1)?;
    }
    ensure!(
        vocabulary.len() < u32::MAX as usize,
        "Pack v4 term ID space exhausted"
    );
    let mut meta = Metadata::new("no-rules-v1", true);
    meta.documents = parsed_sources
        .iter()
        .map(|parsed| parsed.document.clone())
        .collect();
    let remap = |(document, parsed): (usize, ParsedSource)| {
        let document_id = u32::try_from(document)?;
        let mapping = &mappings[document];
        Ok(parsed
            .quads
            .into_iter()
            .map(|quad| Statement {
                quad: quad.map(|term| {
                    if term == DEFAULT_GRAPH {
                        term
                    } else {
                        mapping[term as usize]
                    }
                }),
                asserted: true,
                sources: vec![document_id],
            })
            .collect::<Vec<_>>())
    };
    let remapped = if parsed_sources.len() == 1 {
        parsed_sources
            .into_iter()
            .enumerate()
            .map(remap)
            .collect::<Vec<Result<Vec<_>>>>()
    } else {
        parsed_sources
            .into_par_iter()
            .enumerate()
            .map(remap)
            .collect::<Vec<Result<Vec<_>>>>()
    };
    let statements = remapped
        .into_iter()
        .collect::<Result<Vec<_>>>()?
        .into_iter()
        .flatten()
        .collect();
    // These identities describe this specific Pack v4 source/recipe contract.
    // They do not pretend to be the existing Full manifest's digest formula.
    let serialized = serde_json::to_vec(&meta.documents)?;
    meta.source_tree_digest = format!("{:x}", Sha256::digest(&serialized));
    meta.semantic_fingerprint = format!(
        "{:x}",
        Sha256::digest(format!("pack-v4:no-rules-v1:{}", meta.source_tree_digest).as_bytes())
    );
    PackV4::from_statements(vocabulary, statements, meta)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ontokiln_pack::v4::View;
    use std::io::Write;

    fn file(dir: &std::path::Path, name: &str, body: &str, format: &str) -> Source {
        let path = dir.join(name);
        let mut stream = File::create(&path).unwrap();
        stream.write_all(body.as_bytes()).unwrap();
        Source {
            path,
            document_id: name.into(),
            format: format.into(),
            expected_sha256: format!("{:x}", Sha256::digest(body.as_bytes())),
            base_iri: None,
        }
    }

    #[test]
    fn v4_compiles_turtle_trig_and_nquads_with_scoped_blank_nodes() {
        let dir = tempfile::tempdir().unwrap();
        let sources = vec![
            file(dir.path(), "a.ttl", "_:shared <urn:p> <urn:o> .", "turtle"),
            file(
                dir.path(),
                "b.trig",
                "<urn:g> { _:shared <urn:p> <urn:o> . }",
                "trig",
            ),
            file(
                dir.path(),
                "c.nq",
                "<urn:s> <urn:p> <urn:o> <urn:g> .",
                "nquads",
            ),
        ];
        let pack = compile_sources(&sources).unwrap();
        assert_eq!(pack.quad_count(), 3);
        assert!(pack.metadata().fixpoint_reached);
        assert_eq!(pack.metadata().profile_id, "no-rules-v1");
        assert_eq!(
            pack.matching(None, None, None, Some(DEFAULT_GRAPH), View::Closure)
                .count(),
            1
        );
        assert_eq!(
            pack.union_triples(None, None, None, View::Closure).count(),
            3
        );
        assert_eq!(pack.metadata().documents.len(), 3);
        let target = dir.path().join("compiled.pack");
        pack.save(&target).unwrap();
        let loaded = PackV4::load(&target).unwrap();
        assert_eq!(loaded.quad_count(), pack.quad_count());
        assert_eq!(loaded.metadata(), pack.metadata());
    }

    #[test]
    fn v4_rejects_digest_mismatch() {
        let dir = tempfile::tempdir().unwrap();
        let mut source = file(
            dir.path(),
            "input.nt",
            "<urn:s> <urn:p> <urn:o> .",
            "ntriples",
        );
        source.expected_sha256 = "0".repeat(64);
        assert!(compile_sources(&[source]).is_err());
    }

    #[test]
    fn v4_single_small_source_does_not_require_a_rayon_pool() {
        const CHILD: &str = "ONTOKILN_TEST_NO_RAYON_POOL";
        if std::env::var_os(CHILD).is_none() {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "v4::tests::v4_single_small_source_does_not_require_a_rayon_pool",
                    "--nocapture",
                ])
                .env(CHILD, "1")
                .output()
                .unwrap();
            assert!(
                output.status.success()
                    && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
                "isolated compilation failed: stdout={} stderr={}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }
        // Poison only this child process's global pool without creating threads.
        let error = rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .spawn_handler(|_| Err(std::io::Error::other("test thread spawn denied")))
            .build_global()
            .unwrap_err();
        assert!(error.to_string().contains("test thread spawn denied"));
        let dir = tempfile::tempdir().unwrap();
        let source = file(
            dir.path(),
            "input.ttl",
            "<urn:Dog> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Animal> .\n<urn:Fido> a <urn:Dog> .\n",
            "turtle",
        );
        let pack = compile_sources(&[source]).unwrap();
        assert_eq!(pack.quad_count(), 2);
        assert_eq!(pack.metadata().documents.len(), 1);
        let saved = dir.path().join("compiled.pack");
        pack.save(&saved).unwrap();
        assert_eq!(PackV4::load(&saved).unwrap().metadata(), pack.metadata());
    }

    #[test]
    fn v4_parallel_source_parsing_preserves_pack_bytes() {
        let dir = tempfile::tempdir().unwrap();
        let sources = vec![
            file(
                dir.path(),
                "first.nt",
                concat!(
                    "_:shared <urn:p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n",
                    "<urn:s> <urn:p> <urn:o> .\n",
                    "<urn:s> <urn:p> <urn:o> .\n"
                ),
                "ntriples",
            ),
            file(
                dir.path(),
                "second.trig",
                concat!(
                    "<urn:g> { _:shared <urn:p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> . }\n",
                    "<urn:s> <urn:p> <urn:o> .\n"
                ),
                "trig",
            ),
            file(
                dir.path(),
                "third.ttl",
                "<urn:s> <urn:p> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer> .",
                "turtle",
            ),
        ];
        let build = |threads| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .unwrap()
                .install(|| compile_sources(&sources).unwrap())
        };
        let serial = build(1);
        let parallel = build(4);
        assert_eq!(parallel.quad_count(), 4);
        assert!(
            parallel
                .term_id("\"01\"^^<http://www.w3.org/2001/XMLSchema#integer>")
                .is_some()
        );
        assert!(
            parallel
                .term_id("\"1\"^^<http://www.w3.org/2001/XMLSchema#integer>")
                .is_some()
        );
        let first = dir.path().join("serial.pack");
        let second = dir.path().join("parallel.pack");
        serial.save(&first).unwrap();
        parallel.save(&second).unwrap();
        assert_eq!(fs::read(first).unwrap(), fs::read(second).unwrap());
    }
}
