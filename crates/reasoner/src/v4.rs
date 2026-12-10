//! SPARQL over a single immutable, materialized Pack v4.
//!
//! This is an in-memory dataset adapter, not another query evaluator. It uses
//! the existing Spareval engine and reads the same SPO/POS/OSP indices consumed
//! by the public Pack API. Query semantics are protected by frozen SPARQL
//! golden cases, explicit dataset-view tests, and independent SHACL oracles.
#[path = "v4/dataset_route.rs"]
mod dataset_route;
use dataset_route::{Route, Scope, route};

use anyhow::{Result, ensure};
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, View};
use oxrdf::Term;
use sparesults::{QueryResultsFormat, QueryResultsSerializer};
use spareval::{InternalQuad, QueryEvaluator, QueryResults, QueryableDataset};
use spargebra::{Query, SparqlParser};
use std::collections::{BTreeSet, HashSet};
use std::io::{self, Write};
use std::path::Path;

#[derive(Clone, Eq, PartialEq, Hash)]
enum Encoded {
    Stored(u32),
    External(Term),
}

/// Ready-to-query immutable dataset. No graph copies or SQLite files are
/// constructed when a query is evaluated.
pub struct EngineV4 {
    pack: PackV4,
    named_asserted: Vec<u32>,
    named_inferred: Vec<u32>,
    named_closure: Vec<u32>,
}
impl EngineV4 {
    pub fn new(pack: PackV4) -> Self {
        let mut asserted = BTreeSet::new();
        let mut inferred = BTreeSet::new();
        for (row, quad) in pack.matching(None, None, None, None, View::Closure) {
            if quad[0] == DEFAULT_GRAPH {
                continue;
            }
            if pack.is_asserted(row) {
                asserted.insert(quad[0]);
            } else {
                inferred.insert(quad[0]);
            }
        }
        let named_closure: Vec<_> = asserted.union(&inferred).copied().collect();
        Self {
            pack,
            named_asserted: asserted.into_iter().collect(),
            named_inferred: inferred.into_iter().collect(),
            named_closure,
        }
    }

    pub fn load_pack(path: &Path) -> Result<Self> {
        Ok(Self::new(PackV4::load(path)?))
    }
    pub fn save_pack(&self, path: &Path) -> Result<()> {
        self.pack.save(path)
    }
    pub fn pack(&self) -> &PackV4 {
        &self.pack
    }

    pub fn execute(&self, query: &Query, view: View) -> Result<Vec<u8>> {
        self.execute_bound(query, view, &[])
    }

    /// Evaluate a prepared query with typed initial variable bindings.
    /// The data graph is immutable and the bindings are request-local.
    pub fn execute_bound(
        &self,
        query: &Query,
        view: View,
        bindings: &[(oxrdf::Variable, oxrdf::Term)],
    ) -> Result<Vec<u8>> {
        self.execute_bound_overlay(query, view, bindings, &[])
    }

    /// Request-scoped derived facts are visible only in the SPARQL default
    /// graph. They neither modify the Pack nor appear in its named graphs.
    pub fn execute_bound_overlay(
        &self,
        query: &Query,
        view: View,
        bindings: &[(oxrdf::Variable, oxrdf::Term)],
        added: &[[Term; 3]],
    ) -> Result<Vec<u8>> {
        self.with_bound_overlay(query, view, bindings, added, |results| {
            let mut output = Vec::new();
            let serializer = QueryResultsSerializer::from_format(QueryResultsFormat::Json);
            match results {
                QueryResults::Boolean(value) => {
                    serializer.serialize_boolean_to_writer(&mut output, value)?;
                }
                QueryResults::Solutions(solutions) => {
                    let mut writer = serializer.serialize_solutions_to_writer(
                        &mut output,
                        solutions.variables().to_vec(),
                    )?;
                    for solution in solutions {
                        writer.serialize(&solution?)?;
                    }
                    writer.finish()?;
                }
                QueryResults::Graph(triples) => {
                    for triple in triples {
                        writeln!(output, "{} .", triple?)?;
                    }
                }
            }
            Ok(output)
        })
    }

    /// Consume derived RDF directly, so the caller can stop before collecting
    /// or serializing the complete result. Each CONSTRUCT has a fresh blank scope.
    pub fn visit_bound_overlay(
        &self,
        query: &Query,
        view: View,
        bindings: &[(oxrdf::Variable, oxrdf::Term)],
        added: &[[Term; 3]],
        mut visit: impl FnMut([Term; 3]) -> Result<()>,
    ) -> Result<()> {
        self.with_bound_overlay(query, view, bindings, added, |results| {
            match results {
                QueryResults::Solutions(rows) => {
                    for name in ["s", "p", "o"] {
                        ensure!(rows.variables().iter().any(|v| v.as_str() == name),
                            "INVALID_QUERY|derived SELECT requires s, p and o columns");
                    }
                    for row in rows {
                        let row = row?;
                        let [s, p, o] = ["s", "p", "o"].map(|name| row.get(name).cloned()
                            .ok_or_else(|| anyhow::anyhow!("INVALID_QUERY|derived query returned an unbound RDF term")));
                        let (s, p, o) = (s?, p?, o?);
                        ensure!(matches!(s, Term::NamedNode(_) | Term::BlankNode(_)) && matches!(p, Term::NamedNode(_)),
                            "INVALID_QUERY|derived query returned an invalid RDF subject or predicate");
                        visit([s, p, o])?;
                    }
                }
                QueryResults::Graph(rows) => {
                    let mut blanks = std::collections::HashMap::<oxrdf::BlankNode, oxrdf::BlankNode>::new();
                    for row in rows {
                        let row = row?;
                        let triple = [row.subject.into(), row.predicate.into(), row.object]
                            .map(|term| if let Term::BlankNode(blank) = term {
                                Term::BlankNode(blanks.entry(blank).or_default().clone())
                            } else { term });
                        visit(triple)?;
                    }
                }
                QueryResults::Boolean(_) => anyhow::bail!("INVALID_QUERY|derived query requires SELECT or CONSTRUCT"),
            }
            Ok(())
        })
    }

    fn with_bound_overlay<T>(
        &self,
        query: &Query,
        view: View,
        bindings: &[(oxrdf::Variable, oxrdf::Term)],
        added: &[[Term; 3]],
        consume: impl FnOnce(QueryResults<'_>) -> Result<T>,
    ) -> Result<T> {
        // Query admission (local SELECT/ASK, no SERVICE/FROM) is the caller's
        // responsibility; the engine API enforces it before dispatch.
        ensure!(
            self.pack.metadata().fixpoint_reached || view == View::Asserted,
            "inferred/closure view requires completed materialization"
        );
        let names = match view {
            View::Asserted => &self.named_asserted,
            View::Inferred => &self.named_inferred,
            View::Closure => &self.named_closure,
        };
        let encode = |term: &Term| {
            self.pack
                .term_id(&term.to_string())
                .map_or_else(|| Encoded::External(term.clone()), Encoded::Stored)
        };
        let overlay: HashSet<[Encoded; 3]> = added
            .iter()
            .map(|[s, p, o]| [encode(s), encode(p), encode(o)])
            .collect();
        let graph = Dataset {
            pack: &self.pack,
            view,
            names,
            overlay: &overlay,
        };
        // Spareval exposes initial variables to all optimizer passes before
        // evaluation, preserving FILTER-only inputs and projection scopes.
        let evaluator = QueryEvaluator::new();
        let mut prepared = evaluator.prepare(query);
        for (variable, term) in bindings {
            prepared = prepared.substitute_variable(variable.clone(), term.clone());
        }
        consume(prepared.explain(graph).0?)
    }

    pub fn select_or_ask(&self, text: &str, view: View) -> Result<Vec<u8>> {
        let query = SparqlParser::new().parse_query(text)?;
        ensure!(
            matches!(query, Query::Select { .. } | Query::Ask { .. }),
            "Pack v4 query requires SELECT or ASK"
        );
        self.execute(&query, view)
    }
}

struct Dataset<'a> {
    pack: &'a PackV4,
    view: View,
    names: &'a [u32],
    overlay: &'a HashSet<[Encoded; 3]>,
}
impl<'a> QueryableDataset<'a> for Dataset<'a> {
    type InternalTerm = Encoded;
    type Error = io::Error;

    fn internalize_term(&self, term: Term) -> io::Result<Encoded> {
        Ok(self
            .pack
            .term_id(&term.to_string())
            .map_or(Encoded::External(term), Encoded::Stored))
    }
    fn externalize_term(&self, term: Encoded) -> io::Result<Term> {
        match term {
            Encoded::Stored(id) => self
                .pack
                .term(id)
                .ok_or_else(|| io::Error::other("invalid Pack v4 term ID"))?
                .parse::<Term>()
                .map_err(io::Error::other),
            Encoded::External(t) => Ok(t),
        }
    }
    fn internal_named_graphs(&self) -> impl Iterator<Item = io::Result<Encoded>> + use<'a> {
        self.names.iter().copied().map(|id| Ok(Encoded::Stored(id)))
    }
    fn contains_internal_graph_name(&self, graph: &Encoded) -> io::Result<bool> {
        Ok(matches!(graph, Encoded::Stored(id) if self.names.contains(id)))
    }
    fn internal_quads_for_pattern(
        &self,
        subject: Option<&Encoded>,
        predicate: Option<&Encoded>,
        object: Option<&Encoded>,
        graph: Option<Option<&Encoded>>,
    ) -> impl Iterator<Item = io::Result<InternalQuad<Encoded>>> + use<'a> {
        type Rows<'b> = Box<dyn Iterator<Item = io::Result<InternalQuad<Encoded>>> + 'b>;
        let bound = |term: Option<&Encoded>| -> Option<Option<u32>> {
            match term {
                None => Some(None),
                Some(Encoded::Stored(id)) => Some(Some(*id)),
                Some(Encoded::External(_)) => None,
            }
        };
        let subject_bound = subject.cloned();
        let predicate_bound = predicate.cloned();
        let object_bound = object.cloned();
        let overlay = self.overlay;
        let overlay_rows = overlay
            .iter()
            .filter(move |row| {
                subject_bound.as_ref().is_none_or(|s| s == &row[0])
                    && predicate_bound.as_ref().is_none_or(|p| p == &row[1])
                    && object_bound.as_ref().is_none_or(|o| o == &row[2])
            })
            .map(|row| {
                Ok(InternalQuad {
                    subject: row[0].clone(),
                    predicate: row[1].clone(),
                    object: row[2].clone(),
                    graph_name: None,
                })
            });
        let packed = match (bound(subject), bound(predicate), bound(object)) {
            (Some(s), Some(p), Some(o)) => Some([s, p, o]),
            _ => None,
        };
        let scope = match graph {
            Some(None) => Scope::DefaultGraph,
            None => Scope::AllNamed,
            Some(Some(Encoded::Stored(id))) => {
                Scope::Named(*id, packed.is_some() && self.names.contains(id))
            }
            Some(Some(Encoded::External(_))) => Scope::AbsentNamed,
        };
        let [s, p, o] = packed.unwrap_or_default();
        let pack = self.pack;
        let view = self.view;
        match route(scope, packed.is_some()) {
            Route::OverlayOnly => Box::new(overlay_rows) as Rows<'a>,
            Route::Empty => Box::new(std::iter::empty()) as Rows<'a>,
            Route::DefaultUnion => {
                let base = pack
                    .union_triples(s, p, o, view)
                    .filter(move |row| {
                        !overlay.contains(&[
                            Encoded::Stored(row[0]),
                            Encoded::Stored(row[1]),
                            Encoded::Stored(row[2]),
                        ])
                    })
                    .map(|[s, p, o]| {
                        Ok(InternalQuad {
                            subject: Encoded::Stored(s),
                            predicate: Encoded::Stored(p),
                            object: Encoded::Stored(o),
                            graph_name: None,
                        })
                    });
                Box::new(base.chain(overlay_rows)) as Rows<'a>
            }
            Route::OneNamed(graph_id) => {
                Box::new(pack.matching(s, p, o, Some(graph_id), view).map(|(_, q)| {
                    Ok(InternalQuad {
                        subject: Encoded::Stored(q[1]),
                        predicate: Encoded::Stored(q[2]),
                        object: Encoded::Stored(q[3]),
                        graph_name: Some(Encoded::Stored(q[0])),
                    })
                })) as Rows<'a>
            }
            Route::AllNamed => Box::new(
                pack.matching(s, p, o, None, view)
                    .filter(|(_, q)| q[0] != DEFAULT_GRAPH)
                    .map(|(_, q)| {
                        Ok(InternalQuad {
                            subject: Encoded::Stored(q[1]),
                            predicate: Encoded::Stored(q[2]),
                            object: Encoded::Stored(q[3]),
                            graph_name: Some(Encoded::Stored(q[0])),
                        })
                    }),
            ) as Rows<'a>,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ontokiln_pack::v4::{Metadata, Statement};
    fn engine() -> EngineV4 {
        let terms = vec![
            "<urn:g>".into(),
            "<urn:o>".into(),
            "<urn:p>".into(),
            "<urn:s>".into(),
        ];
        let pack = PackV4::from_statements(
            terms,
            vec![
                Statement {
                    quad: [DEFAULT_GRAPH, 3, 2, 1],
                    asserted: true,
                    sources: vec![],
                },
                Statement {
                    quad: [0, 3, 2, 1],
                    asserted: true,
                    sources: vec![],
                },
            ],
            Metadata::new("no-rules-v1", true),
        )
        .unwrap();
        EngineV4::new(pack)
    }
    #[test]
    fn v4_escaped_query_literal_matches_the_canonical_dictionary() {
        let pack = PackV4::from_statements(
            vec![r#""a""#.into(), "<urn:p>".into(), "<urn:s>".into()],
            vec![Statement {
                quad: [DEFAULT_GRAPH, 2, 1, 0],
                asserted: true,
                sources: vec![],
            }],
            Metadata::new("no-rules-v1", true),
        )
        .unwrap();
        let engine = EngineV4::new(pack);
        let response = engine
            .select_or_ask(r#"ASK { <urn:s> <urn:p> "\u0061" }"#, View::Closure)
            .unwrap();
        let result: serde_json::Value = serde_json::from_slice(&response).unwrap();
        assert_eq!(result["boolean"], true);
    }

    #[test]
    fn v4_select_uses_deduplicated_union_and_named_graphs() {
        let engine = engine();
        let query = "SELECT (COUNT(?s) AS ?n) WHERE { ?s <urn:p> <urn:o> }";
        let result = engine.select_or_ask(query, View::Closure).unwrap();
        let json: serde_json::Value = serde_json::from_slice(&result).unwrap();
        assert_eq!(json["results"]["bindings"][0]["n"]["value"], "1");
        let named = engine
            .select_or_ask(
                "SELECT ?g WHERE { GRAPH ?g { <urn:s> <urn:p> <urn:o> } }",
                View::Closure,
            )
            .unwrap();
        let json: serde_json::Value = serde_json::from_slice(&named).unwrap();
        assert_eq!(json["results"]["bindings"][0]["g"]["value"], "urn:g");
    }
    #[test]
    fn request_local_overlay_is_visible_only_to_default_graph() {
        let engine = engine();
        let derived = [[
            "<urn:derived>".parse::<Term>().unwrap(),
            "<urn:p>".parse::<Term>().unwrap(),
            "<urn:o>".parse::<Term>().unwrap(),
        ]];
        let q = SparqlParser::new()
            .parse_query("ASK WHERE { <urn:derived> <urn:p> <urn:o> }")
            .unwrap();
        let inside: serde_json::Value = serde_json::from_slice(
            &engine
                .execute_bound_overlay(&q, View::Closure, &[], &derived)
                .unwrap(),
        )
        .unwrap();
        let outside: serde_json::Value =
            serde_json::from_slice(&engine.execute(&q, View::Closure).unwrap()).unwrap();
        assert_eq!(inside["boolean"], true);
        assert_eq!(outside["boolean"], false);
        let named = SparqlParser::new()
            .parse_query("ASK WHERE { GRAPH <urn:g> { <urn:derived> <urn:p> <urn:o> } }")
            .unwrap();
        let response: serde_json::Value = serde_json::from_slice(
            &engine
                .execute_bound_overlay(&named, View::Closure, &[], &derived)
                .unwrap(),
        )
        .unwrap();
        assert_eq!(response["boolean"], false);
    }

    #[test]
    fn v4_ask_and_pack_reload_retain_results() {
        let engine = engine();
        let query = "ASK WHERE { <urn:s> <urn:p> <urn:o> }";
        let answer = engine.select_or_ask(query, View::Closure).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("v4.pack");
        engine.save_pack(&path).unwrap();
        let restored = EngineV4::load_pack(&path).unwrap();
        assert_eq!(
            answer,
            restored.select_or_ask(query, View::Closure).unwrap()
        );
    }
}
