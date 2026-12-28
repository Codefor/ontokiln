//! SPARQL over a single immutable, materialized Pack v4.
//!
//! This is an in-memory dataset adapter, not another query evaluator. It uses
//! the existing Spareval engine and reads the same SPO/POS/OSP indices consumed
//! by the public Pack API. Query semantics are protected by frozen SPARQL
//! golden cases, explicit dataset-view tests, and independent SHACL oracles.
pub mod controlled;
#[path = "v4/dataset_route.rs"]
mod dataset_route;
mod delivery;

use anyhow::{Result, ensure};
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, View};
use oxrdf::Term;
use sparesults::{QueryResultsFormat, QueryResultsSerializer};
use spareval::{InternalQuad, QueryEvaluator, QueryResults, QueryableDataset};
use spargebra::{Query, SparqlParser};
#[cfg(test)]
use std::collections::BTreeSet;
use std::collections::HashSet;
use std::io::{self, Write};
use std::path::Path;

mod overlay;
type Encoded = overlay::Encoded<Term>;

impl overlay::Terms<Term, io::Error> for PackV4 {
    fn lookup(&self, term: &Term) -> Option<u32> {
        self.term_id(&term.to_string())
    }
    fn read(&self, id: u32) -> io::Result<Term> {
        self.term(id)
            .ok_or_else(|| io::Error::other("invalid Pack v4 term ID"))?
            .parse::<Term>()
            .map_err(io::Error::other)
    }
    fn copy(term: &Term) -> Term {
        term.clone()
    }
}

impl delivery::Names for Vec<u32> {
    fn insert_graph(&mut self, graph: u32) {
        self.push(graph);
    }
}

impl overlay::Equal for Term {
    fn same(left: &Term, right: &Term) -> bool {
        left == right
    }
}

impl overlay::Rows<Term> for HashSet<[Encoded; 3]> {
    fn empty() -> Self {
        Self::new()
    }
    fn add(&mut self, row: [Encoded; 3]) {
        self.insert(row);
    }
    fn contains_row(&self, row: &[Encoded; 3]) -> bool {
        self.contains(row)
    }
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
        let mut asserted = Vec::new();
        let mut inferred = Vec::new();
        let mut named_closure = Vec::new();
        for (graph, has_asserted, has_inferred) in pack.named_graphs() {
            if has_asserted {
                delivery::register(&mut asserted, &mut inferred, graph, true, DEFAULT_GRAPH);
            }
            if has_inferred {
                delivery::register(&mut asserted, &mut inferred, graph, false, DEFAULT_GRAPH);
            }
            named_closure.push(graph);
        }
        Self {
            pack,
            named_asserted: asserted,
            named_inferred: inferred,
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

    /// Write the public SELECT columns while retaining the positions of the
    /// evaluator's internal bindings.
    #[doc(hidden)]
    pub fn execute_projected_bound_overlay(
        &self,
        query: &Query,
        view: View,
        bindings: &[(oxrdf::Variable, Term)],
        added: &[[Term; 3]],
        columns: Vec<oxrdf::Variable>,
        project: impl FnOnce(
            &[oxrdf::Variable],
            &[oxrdf::Variable],
        ) -> Result<Vec<Option<oxrdf::Variable>>>,
    ) -> Result<Vec<u8>> {
        self.with_bound_overlay(query, view, bindings, added, |results| {
            let QueryResults::Solutions(rows) = results else {
                anyhow::bail!("expected SELECT result");
            };
            let slots = project(rows.variables(), &columns)?;
            let mut answer = Vec::new();
            let mut writer = QueryResultsSerializer::from_format(QueryResultsFormat::Json)
                .serialize_solutions_to_writer(&mut answer, columns)?;
            for row in rows {
                let row = row?;
                writer.serialize(
                    slots
                        .iter()
                        .enumerate()
                        .filter_map(|(index, var)| var.as_ref().zip(row.get(index))),
                )?;
            }
            writer.finish()?;
            Ok(answer)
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
        visit: impl FnMut([Term; 3]) -> Result<()>,
    ) -> Result<()> {
        self.with_bound_overlay(query, view, bindings, added, |results| {
            Self::visit_results(results, visit)
        })
    }

    // Both evaluators must reject the same invalid SELECT rows and must
    // deliver template blanks directly, without an RDF text round trip.
    fn visit_results(
        results: QueryResults<'_>,
        mut visit: impl FnMut([Term; 3]) -> Result<()>,
    ) -> Result<()> {
        match results {
            QueryResults::Solutions(rows) => {
                let mut slots = [0; 3];
                for (slot, name) in slots.iter_mut().zip(["s", "p", "o"]) {
                    *slot = rows
                        .variables()
                        .iter()
                        .position(|v| v.as_str() == name)
                        .ok_or_else(|| {
                            anyhow::anyhow!(
                                "INVALID_QUERY|derived SELECT requires s, p and o columns"
                            )
                        })?;
                }
                for row in rows {
                    let row = row?;
                    let [s, p, o] = slots.map(|slot| {
                        row.get(slot).cloned().ok_or_else(|| {
                            anyhow::anyhow!(
                                "INVALID_QUERY|derived query returned an unbound RDF term"
                            )
                        })
                    });
                    let (s, p, o) = (s?, p?, o?);
                    ensure!(
                        matches!(s, Term::NamedNode(_) | Term::BlankNode(_))
                            && matches!(p, Term::NamedNode(_)),
                        "INVALID_QUERY|derived query returned an invalid RDF subject or predicate"
                    );
                    visit([s, p, o])?;
                }
            }
            QueryResults::Graph(rows) => {
                // The evaluator allocates fresh template blanks per solution.
                // A blank from a variable must still join with its source.
                for row in rows {
                    let row = row?;
                    visit([row.subject.into(), row.predicate.into(), row.object])?;
                }
            }
            QueryResults::Boolean(_) => {
                anyhow::bail!("INVALID_QUERY|derived query requires SELECT or CONSTRUCT")
            }
        }
        Ok(())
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
        let names = delivery::names_for(
            view,
            &self.named_asserted,
            &self.named_inferred,
            &self.named_closure,
        );
        let overlay = overlay::build(&self.pack, added);
        let graph = Dataset {
            pack: &self.pack,
            view,
            names,
            overlay: &overlay,
            scope: None,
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

/// Borrow the default union of the closure without building a second dataset.
/// Callers exposing only this graph must disable named graphs on the query.
#[doc(hidden)]
pub fn closure_dataset(pack: &PackV4) -> impl QueryableDataset<'_> {
    closure_source(pack, None)
}

#[doc(hidden)]
pub fn controlled_closure_dataset<'a>(
    pack: &'a PackV4,
    scope: &'a controlled::Execution<'a>,
) -> impl QueryableDataset<'a> {
    controlled::Metered {
        source: closure_source(pack, Some(scope)),
        scope,
    }
}

fn closure_source<'a>(
    pack: &'a PackV4,
    scope: Option<&'a controlled::Execution<'a>>,
) -> Dataset<'a> {
    static EMPTY: std::sync::LazyLock<HashSet<[Encoded; 3]>> =
        std::sync::LazyLock::new(HashSet::new);
    Dataset {
        pack,
        view: View::Closure,
        names: &[],
        overlay: &EMPTY,
        scope,
    }
}

struct Dataset<'a> {
    pack: &'a PackV4,
    view: View,
    names: &'a [u32],
    overlay: &'a HashSet<[Encoded; 3]>,
    scope: Option<&'a controlled::Execution<'a>>,
}
impl<'a> QueryableDataset<'a> for Dataset<'a> {
    type InternalTerm = Encoded;
    type Error = io::Error;

    fn internalize_term(&self, term: Term) -> io::Result<Encoded> {
        Ok(overlay::internalize(self.pack, &term))
    }
    fn externalize_term(&self, term: Encoded) -> io::Result<Term> {
        overlay::externalize(self.pack, term)
    }
    fn internal_named_graphs(&self) -> impl Iterator<Item = io::Result<Encoded>> + use<'a> {
        self.names.iter().copied().map(|id| Ok(Encoded::Stored(id)))
    }
    fn contains_internal_graph_name(&self, graph: &Encoded) -> io::Result<bool> {
        Ok(!delivery::matching_graph(self.names, graph).is_empty())
    }
    fn internal_quads_for_pattern(
        &self,
        subject: Option<&Encoded>,
        predicate: Option<&Encoded>,
        object: Option<&Encoded>,
        graph: Option<Option<&Encoded>>,
    ) -> impl Iterator<Item = io::Result<InternalQuad<Encoded>>> + use<'a> {
        let names = graph.flatten().map_or(self.names, |name| {
            delivery::matching_graph(self.names, name)
        });
        let scan = delivery::plan(names, subject, predicate, object, graph);
        let pattern = [subject.cloned(), predicate.cloned(), object.cloned()];
        let mut rows = self.overlay.iter();
        let overlay_rows =
            std::iter::from_fn(move || delivery::next_added(&mut rows, &pattern)).cloned();
        delivery::dispatch(self, scan, self.view, overlay_rows)
    }
}

type Rows<'a> = Box<dyn Iterator<Item = io::Result<InternalQuad<Encoded>>> + 'a>;

fn default_quad([subject, predicate, object]: [Encoded; 3]) -> io::Result<InternalQuad<Encoded>> {
    Ok(InternalQuad {
        subject,
        predicate,
        object,
        graph_name: None,
    })
}

impl<'a, A: Iterator<Item = [Encoded; 3]> + 'a> delivery::Streams<A, Rows<'a>> for Dataset<'a> {
    fn empty() -> Rows<'a> {
        Box::new(std::iter::empty())
    }

    fn added(extra: A) -> Rows<'a> {
        Box::new(extra.map(default_quad))
    }

    fn union(&self, [s, p, o]: [Option<u32>; 3], view: View, mut extra: A) -> Rows<'a> {
        if let Some(scope) = self.scope {
            let overlay = self.overlay;
            let rows = self
                .pack
                .checked_union_triples(s, p, o, view, || scope.check());
            let packed = rows.filter_map(move |row| match row {
                Ok(row) => overlay::base(overlay, row).map(default_quad),
                Err(error) => Some(Err(error)),
            });
            return Box::new(packed.chain(extra.map(default_quad)));
        }
        let overlay = self.overlay;
        let mut packed = Some(self.pack.union_triples(s, p, o, view));
        Box::new(
            std::iter::from_fn(move || delivery::next_union(&mut packed, overlay, &mut extra))
                .map(default_quad),
        )
    }

    fn named(&self, [s, p, o]: [Option<u32>; 3], graph: Option<u32>, view: View) -> Rows<'a> {
        let mut rows = self.pack.matching(s, p, o, graph, view);
        if let Some(scope) = self.scope {
            let checked = rows.checked(|| scope.check()).filter_map(|row| match row {
                Ok((_, quad)) => delivery::project(&quad, DEFAULT_GRAPH).map(Ok),
                Err(error) => Some(Err(error)),
            });
            return Box::new(checked.map(|row| {
                let ([subject, predicate, object], graph) = row?;
                Ok(InternalQuad {
                    subject,
                    predicate,
                    object,
                    graph_name: Some(graph),
                })
            }));
        }
        let named = std::iter::from_fn(move || delivery::next_named(&mut rows, DEFAULT_GRAPH));
        Box::new(named.map(|([subject, predicate, object], graph)| {
            Ok(InternalQuad {
                subject,
                predicate,
                object,
                graph_name: Some(graph),
            })
        }))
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
    fn lazy_streams_stop_at_each_visible_row() {
        use std::cell::Cell;

        let named_reads = Cell::new(0);
        let mut quads = [
            (0, [DEFAULT_GRAPH, 1, 2, 3]),
            (1, [7, 1, 2, 3]),
            (2, [8, 1, 2, 3]),
        ]
        .into_iter()
        .inspect(|_| named_reads.set(named_reads.get() + 1));
        for (graph, count) in [(7, 2), (8, 3)] {
            let (triple, name) = delivery::next_named::<Term>(&mut quads, DEFAULT_GRAPH).unwrap();
            assert!(name == Encoded::Stored(graph));
            assert!(triple == [1, 2, 3].map(Encoded::Stored));
            assert_eq!(named_reads.get(), count);
        }
        assert!(delivery::next_named::<Term>(&mut quads, DEFAULT_GRAPH).is_none());

        let raw = [[1, 2, 3], [1, 2, 4], [1, 2, 5]];
        let added = raw.map(|t| t.map(Encoded::Stored));
        let pattern = [None, None, Some(Encoded::Stored(4))];
        let mut request = added.iter();
        assert!(delivery::next_added(&mut request, &pattern) == Some(&added[1]));
        assert_eq!(request.len(), 1);
        assert!(delivery::next_added(&mut request, &pattern).is_none());

        let overlay = HashSet::from([added[0].clone(), added[2].clone()]);
        let mut calls = 0;
        let mut packed = Some(std::iter::from_fn(|| {
            calls += 1;
            assert!(calls <= 4, "polled the Pack after exhaustion");
            raw.get(calls - 1).copied()
        }));
        let mut extra = [added[2].clone(), added[0].clone()].into_iter();
        let mut pull = || delivery::next_union(&mut packed, &overlay, &mut extra);
        assert!(pull() == Some(added[1].clone()));
        assert!(pull() == Some(added[2].clone()));
        assert!(pull() == Some(added[0].clone()));
        assert!(pull().is_none());
        assert!(pull().is_none());
        assert_eq!(calls, 4);
    }

    // Inspect rows before the SPARQL evaluator can discard extra results.
    // Each column has two stored choices, a wildcard and a foreign value.
    #[test]
    fn dataset_bound_rows_match_direct_filtering() {
        let words = ["a", "b", "o", "p", "q", "s", "t", "x", "foreign", "other"]
            .map(|x| format!("<urn:{x}>"));
        let facts = [
            ([DEFAULT_GRAPH, 5, 3, 2], true),
            ([DEFAULT_GRAPH, 6, 4, 7], false),
            ([0, 5, 3, 2], true),
            ([1, 5, 3, 2], false),
            ([0, 6, 3, 2], false),
            ([1, 5, 4, 2], true),
            ([1, 5, 3, 7], true),
        ];
        let pack = PackV4::from_statements(
            words[..8].to_vec(),
            facts
                .map(|(quad, asserted)| Statement {
                    quad,
                    asserted,
                    sources: vec![],
                })
                .into(),
            Metadata::new("datalog-v1", true),
        )
        .unwrap();
        let engine = EngineV4::new(pack);
        // A foreign subject, overlap with Pack, repeated request rows, and
        // two different external objects that must not compare equal.
        let extras = [
            [8, 3, 7],
            [5, 3, 2],
            [6, 8, 2],
            [5, 3, 8],
            [5, 3, 8],
            [5, 3, 9],
        ];
        let terms = words.each_ref().map(|s| s.parse::<Term>().unwrap());
        let id = |term| match term {
            Encoded::Stored(id) if id < 8 => id,
            Encoded::External(t) if t == terms[8] => 8,
            Encoded::External(t) if t == terms[9] => 9,
            _ => panic!("wrong term encoding"),
        };
        for extra in [&[][..], &extras[..]] {
            let added: Vec<_> = extra
                .iter()
                .map(|row| row.map(|i| terms[i as usize].clone()))
                .collect();
            let overlay = overlay::build(&engine.pack, &added);
            let choices = |a, b| [None, Some(a), Some(b), Some(8)];
            for (view, names) in [
                (View::Asserted, &engine.named_asserted),
                (View::Inferred, &engine.named_inferred),
                (View::Closure, &engine.named_closure),
            ] {
                let dataset = Dataset {
                    pack: &engine.pack,
                    view,
                    names,
                    overlay: &overlay,
                    scope: None,
                };
                let terms = terms
                    .each_ref()
                    .map(|t| dataset.internalize_term(t.clone()).unwrap());
                let term = |i: u32| &terms[i as usize];
                // None means all named graphs. Compare a real graph, another
                // graph, a stored non-graph, and a missing name separately.
                for graph in [
                    Some(DEFAULT_GRAPH),
                    None,
                    Some(0),
                    Some(1),
                    Some(5),
                    Some(8),
                ] {
                    let scope = graph.map(|g| (g != DEFAULT_GRAPH).then(|| term(g)));
                    for s in choices(5, 6) {
                        for p in choices(3, 4) {
                            for o in choices(2, 7) {
                                let mut expected = BTreeSet::new();
                                for ([g, a, b, c], asserted) in facts {
                                    let visible = match view {
                                        View::Asserted => asserted,
                                        View::Inferred => !asserted,
                                        View::Closure => true,
                                    };
                                    if !visible
                                        || s.is_some_and(|v| v != a)
                                        || p.is_some_and(|v| v != b)
                                        || o.is_some_and(|v| v != c)
                                    {
                                        continue;
                                    }
                                    if graph == Some(DEFAULT_GRAPH) {
                                        expected.insert([DEFAULT_GRAPH, a, b, c]);
                                    } else if g != DEFAULT_GRAPH && graph.is_none_or(|x| x == g) {
                                        expected.insert([g, a, b, c]);
                                    }
                                }
                                if graph == Some(DEFAULT_GRAPH) {
                                    for &[a, b, c] in extra {
                                        if s.is_none_or(|v| v == a)
                                            && p.is_none_or(|v| v == b)
                                            && o.is_none_or(|v| v == c)
                                        {
                                            expected.insert([DEFAULT_GRAPH, a, b, c]);
                                        }
                                    }
                                }
                                let mut actual: Vec<_> = dataset
                                    .internal_quads_for_pattern(
                                        s.map(term),
                                        p.map(term),
                                        o.map(term),
                                        scope,
                                    )
                                    .map(|row| {
                                        let row = row.unwrap();
                                        [
                                            row.graph_name.map(id).unwrap_or(DEFAULT_GRAPH),
                                            id(row.subject),
                                            id(row.predicate),
                                            id(row.object),
                                        ]
                                    })
                                    .collect();
                                actual.sort_unstable();
                                assert_eq!(
                                    actual,
                                    expected.into_iter().collect::<Vec<_>>(),
                                    "{view:?} {graph:?} {s:?} {p:?} {o:?} {extra:?}"
                                );
                            }
                        }
                    }
                }
            }
        }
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
    fn overlapping_and_repeated_local_facts_preserve_exact_solution_counts() {
        let engine = engine();
        let triple = |s: &str, p: &str, o: &str| [s, p, o].map(|v| v.parse::<Term>().unwrap());
        let old = triple("<urn:s>", "<urn:p>", "<urn:o>");
        let new = triple("<urn:s>", "<urn:p>", "\"outside\"");
        let rows = [
            old.clone(),
            old,
            new.clone(),
            new,
            triple("<urn:t>", "<urn:q>", "<urn:o>"),
        ];
        for (pattern, view, count) in [
            ("?s ?p ?o", View::Closure, "3"),
            ("<urn:s> <urn:p> ?o", View::Asserted, "2"),
            ("?s <urn:p> <urn:o>", View::Closure, "1"),
            ("?s <urn:p> \"outside\"", View::Closure, "1"),
            ("?s <urn:q> \"outside\"", View::Closure, "0"),
            ("GRAPH ?g { ?s ?p ?o }", View::Closure, "1"),
            ("GRAPH <urn:g> { ?s ?p ?o }", View::Closure, "1"),
            ("GRAPH <urn:g> { ?s ?p ?o }", View::Inferred, "0"),
            ("GRAPH <urn:t> { ?s ?p ?o }", View::Closure, "0"),
        ] {
            let query = SparqlParser::new()
                .parse_query(&format!("SELECT (COUNT(*) AS ?n) WHERE {{ {pattern} }}"))
                .unwrap();
            let response = engine
                .execute_bound_overlay(&query, view, &[], &rows)
                .unwrap();
            let json: serde_json::Value = serde_json::from_slice(&response).unwrap();
            assert_eq!(
                json["results"]["bindings"][0]["n"]["value"], count,
                "{pattern}"
            );
        }
        assert_eq!(engine.pack().quad_count(), 2);
        assert!(overlay::externalize(engine.pack(), Encoded::Stored(u32::MAX)).is_err());
    }

    #[test]
    fn named_scans_keep_physical_identity_in_each_view() {
        let pack = PackV4::from_statements(
            ["<urn:a>", "<urn:b>", "<urn:o>", "<urn:p>", "<urn:s>"]
                .map(String::from)
                .into(),
            [(0, true), (1, false), (DEFAULT_GRAPH, true)]
                .map(|(g, asserted)| Statement {
                    quad: [g, 4, 3, 2],
                    asserted,
                    sources: vec![],
                })
                .into(),
            Metadata::new("datalog-v1", true),
        )
        .unwrap();
        let engine = EngineV4::new(pack);
        for (view, expected) in [
            (View::Asserted, vec!["urn:a"]),
            (View::Inferred, vec!["urn:b"]),
            (View::Closure, vec!["urn:a", "urn:b"]),
        ] {
            let result = engine
                .select_or_ask(
                    "SELECT ?g ?s ?p ?o WHERE { GRAPH ?g { ?s ?p ?o } } ORDER BY ?g",
                    view,
                )
                .unwrap();
            let response: serde_json::Value = serde_json::from_slice(&result).unwrap();
            let bindings = response["results"]["bindings"].as_array().unwrap();
            assert_eq!(bindings.len(), expected.len());
            for (binding, graph) in bindings.iter().zip(expected) {
                assert_eq!(binding["g"]["value"], graph);
                assert_eq!(binding["s"]["value"], "urn:s");
                assert_eq!(binding["p"]["value"], "urn:p");
                assert_eq!(binding["o"]["value"], "urn:o");
            }
        }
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
