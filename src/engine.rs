//! Embeddable, immutable in-memory ontology engine.
//! Compilation returns a live Reasoner and a persistable Pack, not a service.
//! SHACL shares a lazily built validation graph across requests.
pub mod controlled;
pub mod governed;
/// On-demand evidence for materialized Pack facts.
pub use ontokiln_compiler::v4_materialize::witness as explain;
pub(crate) mod isolation;
pub mod provenance;
mod publication;

use crate::rdf_graph::Graph;
use anyhow::{Context, Result, ensure};
use ontokiln_compiler::{
    v4::{PreparedSources, Source, prepare_sources},
    v4_materialize::{Materialization, Rule},
};
use ontokiln_pack::v4::{PackV4, View};
use ontokiln_reasoner::{
    parameters::{self, Parameter, ValuesTable},
    v4::EngineV4,
};
use oxigraph::io::{RdfFormat, RdfParser};
use oxrdf::{Term, Variable};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

/// Request-scoped derived data and intermediate/fact budget configuration.
#[derive(Clone, Copy)]
pub struct DerivedOptions<'a> {
    pub queries: &'a [String],
    pub max_derived_facts: u64,
    pub max_intermediate_rows: u64,
}

// The set is shared across all assets of one request, never across requests.
trait DerivedFacts<F> {
    fn size(&self) -> u64;
    fn known(&self, fact: &F) -> bool;
    fn remember(&mut self, fact: &F) -> bool;
}

impl DerivedFacts<[Term; 3]> for std::collections::HashSet<[Term; 3]> {
    fn size(&self) -> u64 {
        self.len() as u64
    }
    fn known(&self, fact: &[Term; 3]) -> bool {
        self.contains(fact)
    }
    fn remember(&mut self, fact: &[Term; 3]) -> bool {
        self.insert(fact.clone())
    }
}

enum DerivedCharge {
    Overflow,
    Rows,
    Facts,
    Accept(u64, bool),
}

// Q2. Every visit costs one row, including duplicates. A full set can
// still admit duplicates. A rejected visit must not change the set.
fn charge_derived<F, S: DerivedFacts<F>>(
    seen: &mut S,
    fact: &F,
    visited: u64,
    max_intermediate_rows: u64,
    max_derived_facts: u64,
) -> DerivedCharge {
    let Some(visited) = visited.checked_add(1) else {
        return DerivedCharge::Overflow;
    };
    match (
        visited <= max_intermediate_rows,
        seen.size() < max_derived_facts,
    ) {
        (false, _) => DerivedCharge::Rows,
        (true, true) => DerivedCharge::Accept(visited, seen.remember(fact)),
        (true, false) => {
            if seen.known(fact) {
                DerivedCharge::Accept(visited, false)
            } else {
                DerivedCharge::Facts
            }
        }
    }
}

struct BoundRequest<'a> {
    engine: &'a EngineV4,
    query: &'a str,
    view: View,
    parameters: &'a BTreeMap<String, Parameter>,
    rdf_bindings: &'a BTreeMap<String, String>,
    values: &'a [ValuesTable],
    overlay: &'a [[Term; 3]],
}

type InitialTerms = Vec<(Variable, Term)>;

// Apply the public projection to the plan before the evaluator writes a row.
struct BoundPlan {
    query: spargebra::Query,
    bindings: InitialTerms,
    columns: Option<Vec<Variable>>,
}

impl
    crate::query::request::Execution<
        spargebra::Query,
        InitialTerms,
        Vec<String>,
        BoundPlan,
        anyhow::Error,
    > for BoundRequest<'_>
{
    fn prepare(&self) -> Result<spargebra::Query> {
        parameters::bind_tables(
            crate::query::parse_local_query(self.query)?,
            self.parameters,
            self.values,
        )
    }
    fn has_bindings(&self) -> bool {
        !self.rdf_bindings.is_empty()
    }
    fn select(query: &spargebra::Query) -> bool {
        matches!(query, spargebra::Query::Select { .. })
    }
    fn expose(
        &self,
        mut query: spargebra::Query,
    ) -> Result<(spargebra::Query, Option<Vec<String>>)> {
        let columns = crate::query::expose_bindings(&mut query, self.rdf_bindings.keys().cloned())?;
        Ok((query, columns))
    }
    fn terms(&self) -> Result<InitialTerms> {
        self.rdf_bindings
            .iter()
            .map(|(name, value)| Ok((Variable::new(name)?, value.parse::<Term>()?)))
            .collect()
    }
    fn execute(&self, query: spargebra::Query, bindings: InitialTerms) -> Result<BoundPlan> {
        Ok(BoundPlan {
            query,
            bindings,
            columns: None,
        })
    }
    fn restrict(mut plan: BoundPlan, columns: Vec<String>) -> Result<BoundPlan> {
        plan.columns = Some(
            columns
                .into_iter()
                .map(Variable::new)
                .collect::<Result<Vec<_>, _>>()?,
        );
        Ok(plan)
    }
}

impl BoundRequest<'_> {
    fn deliver(&self, plan: BoundPlan) -> Result<Vec<u8>> {
        let BoundPlan {
            query,
            bindings,
            columns,
        } = plan;
        let Some(columns) = columns else {
            return self
                .engine
                .execute_bound_overlay(&query, self.view, &bindings, self.overlay);
        };
        self.engine.execute_projected_bound_overlay(
            &query,
            self.view,
            &bindings,
            self.overlay,
            columns,
            |variables, columns| {
                let keep: BTreeSet<_> = columns.iter().collect();
                let mut slots: Vec<_> = variables.iter().cloned().map(Some).collect();
                crate::query::request::project(&mut slots, &keep)?;
                Ok(slots)
            },
        )
    }
}

pub struct OntologyEngine {
    reasoner: EngineV4,
    validation_graph: crate::shacl::NativeCache<Graph>,
    native_graph: crate::shacl::NativeCache,
    shacl_schemas: crate::shacl::SchemaCache,
}
impl publication::Reader<PackV4, anyhow::Error> for OntologyEngine {
    fn marked(pack: &PackV4) -> bool {
        pack.metadata().fixpoint_reached
    }
    fn incomplete() -> anyhow::Error {
        anyhow::anyhow!("complete materialization required for OntologyEngine")
    }
    fn initialize(pack: PackV4) -> Self {
        Self {
            reasoner: EngineV4::new(pack),
            validation_graph: crate::shacl::NativeCache::default(),
            native_graph: crate::shacl::NativeCache::default(),
            shacl_schemas: crate::shacl::SchemaCache::default(),
        }
    }
}
impl OntologyEngine {
    /// Build and fully materialize a new ontology. Failure never publishes Pack.
    pub fn build(
        sources: &[Source],
        profile: &str,
        rules: &[Rule],
    ) -> Result<(Self, Materialization)> {
        publication::built(prepare_sources(sources).and_then(|p| p.build(&[], profile, rules)))
    }
    /// Finish a frozen preparation with additional sources and the same rule semantics.
    pub fn build_prepared(
        prepared: PreparedSources,
        additional_sources: &[Source],
        profile: &str,
        rules: &[Rule],
    ) -> Result<(Self, Materialization)> {
        publication::built(prepared.build(additional_sources, profile, rules))
    }
    /// Load a trusted producer's bytes. The file checksum is not evidence
    /// of provenance. Use a separately trusted manifest for distributed Packs.
    pub fn load_pack(path: &Path) -> Result<Self> {
        publication::publish(PackV4::load(path))
    }
    /// Verify the shared artifact descriptor without requiring producer/reader equality.
    pub fn load_pack_with_manifest(path: &Path, manifest: &Value) -> Result<Self> {
        publication::publish(crate::artifact::load_pack(path, manifest))
    }
    /// For an already authenticated producer. The completion bit does
    /// not independently establish semantic closure of arbitrary statements.
    pub fn from_pack(pack: PackV4) -> Result<Self> {
        publication::publish(Ok(pack))
    }
    /// Saving does not evict or rebuild the live Reasoner.
    pub fn save_pack(&self, path: &Path) -> Result<()> {
        self.reasoner.save_pack(path)
    }
    pub fn pack(&self) -> &PackV4 {
        self.reasoner.pack()
    }
    /// Local SELECT/ASK. Output is the standard SPARQL Results JSON.
    pub fn query(&self, query: &str, view: View) -> Result<Vec<u8>> {
        let admitted = crate::query::parse_local_query(query)?;
        self.reasoner.execute(&admitted, view)
    }
    /// Apply typed query parameters, VALUES tables and RDF initial bindings.
    /// Uses the common SPARQL parser/algebra binding machinery.
    /// Binding-only variables are never added to public SELECT columns.
    pub fn query_bound(
        &self,
        query: &str,
        view: View,
        parameters: &BTreeMap<String, Parameter>,
        rdf_bindings: &BTreeMap<String, String>,
        values: &[ValuesTable],
    ) -> Result<Vec<u8>> {
        self.query_with_overlay(query, view, parameters, rdf_bindings, values, &[])
    }

    fn query_with_overlay(
        &self,
        query: &str,
        view: View,
        parameters: &BTreeMap<String, Parameter>,
        rdf_bindings: &BTreeMap<String, String>,
        values: &[ValuesTable],
        overlay: &[[Term; 3]],
    ) -> Result<Vec<u8>> {
        let request = BoundRequest {
            engine: &self.reasoner,
            query,
            view,
            parameters,
            rdf_bindings,
            values,
            overlay,
        };
        let plan = crate::query::request::run(&request)?;
        request.deliver(plan)
    }

    /// Execute an ordered chain of local CONSTRUCT or SELECT s/p/o assets.
    /// New facts are only visible to this request's subsequent derived queries
    /// and final SELECT/ASK. The live Pack and its named graphs are immutable.
    pub fn query_with_derived(
        &self,
        query: &str,
        view: View,
        parameters: &BTreeMap<String, Parameter>,
        rdf_bindings: &BTreeMap<String, String>,
        values: &[ValuesTable],
        options: DerivedOptions<'_>,
    ) -> Result<Vec<u8>> {
        let overlay = self.derive_overlay(view, parameters, rdf_bindings, values, options, None)?;
        self.query_with_overlay(query, view, parameters, rdf_bindings, values, &overlay)
    }

    // Shared admission, typed input, budget charging and overlay isolation.
    // The ordinary path does not allocate a report or install evaluator probes.
    fn derive_overlay(
        &self,
        view: View,
        parameters: &BTreeMap<String, Parameter>,
        rdf_bindings: &BTreeMap<String, String>,
        values: &[ValuesTable],
        options: DerivedOptions<'_>,
        mut trace: Option<controlled::Trace<'_>>,
    ) -> Result<Vec<[Term; 3]>> {
        let derived_queries = options.queries;
        let max_derived_facts = options.max_derived_facts;
        let max_intermediate_rows = options.max_intermediate_rows;
        use std::collections::HashSet;
        ensure!(
            derived_queries.len() <= 32,
            "INVALID_REQUEST|at most 32 derived queries are allowed"
        );
        let mut unique = HashSet::<[Term; 3]>::new();
        let mut visited = 0_u64;
        let bindings = rdf_bindings
            .iter()
            .map(|(name, value)| Ok((Variable::new(name)?, value.parse::<Term>()?)))
            .collect::<Result<Vec<_>>>()?;
        let scope = trace.as_ref().map(|trace| trace.scope);
        let mut scenario = trace.as_mut().and_then(|t| t.scenario.take());
        isolation::derive(
            derived_queries,
            |text: &String, overlay: &[[Term; 3]]| -> Result<_> {
                let previous = visited;
                let known = unique.len();
                let mut pass = || -> Result<_> {
                    let mut prepared = parameters::bind_tables(
                        crate::query::parse_local_derived_query(text)?,
                        parameters,
                        values,
                    )?;
                    let reserved = match &mut scenario {
                        Some(inputs) => inputs.bind_stage(&mut prepared)?,
                        None => None,
                    };
                    let is_select = matches!(prepared, spargebra::Query::Select { .. });
                    if is_select && !rdf_bindings.is_empty() {
                        let columns = crate::query::expose_bindings(
                            &mut prepared,
                            rdf_bindings.keys().cloned(),
                        )?
                        .context("INVALID_QUERY|missing derived SELECT projection")?;
                        ensure!(
                            crate::query::request::derived_columns(&columns),
                            "INVALID_QUERY|derived SELECT requires s, p and o columns"
                        );
                    }
                    let mut next = Vec::new();
                    let accept = |fact: [Term; 3]| -> Result<()> {
                        ensure!(
                            reserved != Some(&fact[1]),
                            "derived facts may not write the reserved input predicate"
                        );
                        match charge_derived(
                            &mut unique,
                            &fact,
                            visited,
                            max_intermediate_rows,
                            max_derived_facts,
                        ) {
                            DerivedCharge::Overflow => anyhow::bail!(
                                "BUDGET_EXHAUSTED|derived intermediate counter overflow"
                            ),
                            DerivedCharge::Rows => anyhow::bail!(
                                "BUDGET_EXHAUSTED|derived query intermediate row limit"
                            ),
                            DerivedCharge::Facts => {
                                anyhow::bail!("BUDGET_EXHAUSTED|derived query fact limit")
                            }
                            DerivedCharge::Accept(count, emit) => {
                                visited = count;
                                if emit {
                                    next.push(fact);
                                }
                            }
                        }
                        Ok(())
                    };
                    match scope {
                        Some(scope) => scope.visit_overlay(
                            &self.reasoner,
                            &prepared,
                            view,
                            &bindings,
                            overlay,
                            accept,
                        )?,
                        None => self
                            .reasoner
                            .visit_bound_overlay(&prepared, view, &bindings, overlay, accept)?,
                    }
                    Ok(next)
                };
                if let Some(trace) = &mut trace {
                    let (result, metrics) = trace.scope.measure(pass);
                    trace.stages.push(controlled::DerivedStage {
                        index: trace.stages.len() + 1,
                        complete: result.is_ok(),
                        intermediate_rows: visited - previous,
                        distinct_facts: unique.len() - known,
                        metrics,
                    });
                    result
                } else {
                    pass()
                }
            },
        )
    }

    /// Execute a local CONSTRUCT or SELECT s/p/o derived-query asset.
    /// Results are request-scoped; this never changes the immutable Pack.
    pub fn derived_query(&self, query: &str, view: View) -> Result<Vec<u8>> {
        let parsed = crate::query::parse_local_derived_query(query)?;
        self.reasoner.execute(&parsed, view)
    }

    pub(crate) fn data_graph(&self) -> &Graph {
        self.data_graph_in_scope(None)
            .expect("validated Pack data graph")
    }

    fn data_graph_in_scope(
        &self,
        scope: Option<&ontokiln_reasoner::v4::controlled::Execution<'_>>,
    ) -> Result<&Graph> {
        self.validation_graph.get_or_build(scope, || {
            build_validation_graph(self.pack(), scope.map(|scope| move || scope.check()))
        })
    }

    pub(crate) fn validation_shape_graph<'a>(
        &'a self,
        shapes: Option<&'a Graph>,
        scope: Option<&ontokiln_reasoner::v4::controlled::Execution<'_>>,
    ) -> Result<&'a Graph> {
        let shapes = match (shapes, scope) {
            (None, Some(scope)) => Some(self.data_graph_in_scope(Some(scope))?),
            (shapes, _) => shapes,
        };
        Ok(shapes.unwrap_or_else(|| self.data_graph()))
    }
    /// Parse and validate the supplied frozen external Shapes source files.
    /// It accepts the same four local RDF source formats as Full. Each source
    /// has its own blank-node scope, and no file bytes are trusted without
    /// checking the caller's SHA-256 precondition.
    pub fn validate_shape_sources(
        &self,
        sources: &[Source],
        selected_shapes: Option<&BTreeSet<String>>,
        focus_node: Option<&str>,
        max_depth: usize,
    ) -> Result<Value> {
        let shapes = read_shape_sources(sources, |_, _| {})?;
        self.validate(Some(&shapes), selected_shapes, focus_node, max_depth)
    }

    /// Validate external Shapes, or Shapes within the data graph when None.
    /// The data graph is the distinct union of every asserted/inferred quad,
    /// independent of the query view, matching Full's SHACL semantics.
    pub fn validate(
        &self,
        shapes: Option<&Graph>,
        selected_shapes: Option<&BTreeSet<String>>,
        focus_node: Option<&str>,
        max_depth: usize,
    ) -> Result<Value> {
        let report =
            self.validate_in_scope::<Value>(shapes, selected_shapes, focus_node, max_depth, None)?;
        let mut output = json!({
            "conforms":report.conforms,
            "checked_shapes":report.checked,
            "violations":report.count,
        });
        output["report"] = crate::shacl::ValidationReport::into_value(report.report);
        Ok(output)
    }

    pub(crate) fn validate_in_scope<R: crate::shacl::ValidationRow>(
        &self,
        shapes: Option<&Graph>,
        selected_shapes: Option<&BTreeSet<String>>,
        focus_node: Option<&str>,
        max_depth: usize,
        scope: Option<&ontokiln_reasoner::v4::controlled::Execution<'_>>,
    ) -> Result<crate::shacl::Validation<R>> {
        crate::rdf_graph::check_scope(scope)?;
        let (shapes, data) = match shapes {
            Some(shapes) => (
                Some(self.validation_shape_graph(Some(shapes), scope)?),
                crate::rdf_graph::GraphSource::Resident(self),
            ),
            None => (None, crate::rdf_graph::GraphSource::Embedded(self)),
        };
        let report = crate::shacl::validate_with_native_cache(
            data,
            shapes,
            selected_shapes,
            focus_node,
            max_depth,
            crate::shacl::ValidationCaches {
                native: &self.native_graph,
                schemas: &self.shacl_schemas,
                pack: self.pack(),
            },
            scope,
        )?;
        crate::rdf_graph::check_scope(scope)?;
        Ok(report)
    }
}

fn build_validation_graph(
    pack: &PackV4,
    check: Option<impl FnMut() -> std::io::Result<()>>,
) -> Result<Graph> {
    let view = crate::shacl::targets::data_view();
    let decode = |[s, p, o]: [u32; 3]| {
        [
            pack.term(s).expect("validated Pack subject ID").to_owned(),
            pack.term(p)
                .expect("validated Pack predicate ID")
                .to_owned(),
            pack.term(o).expect("validated Pack object ID").to_owned(),
        ]
    };
    let triples = if let Some(mut check) = check {
        // A stopped scan drops its rows before constructing the ordered set.
        let rows = pack
            .checked_union_triples(None, None, None, view, &mut check)
            .map(|row| row.map(decode))
            .collect::<std::io::Result<Vec<_>>>()?;
        check()?;
        rows.into_iter().collect()
    } else {
        pack.union_triples(None, None, None, view)
            .map(decode)
            .collect()
    };
    Ok(Graph { triples })
}

// Observe the scoped subject before union deduplication, from the same
// verified bytes used for validation. The normal call has a no-op observer.
fn read_shape_sources(sources: &[Source], mut observe: impl FnMut(usize, &str)) -> Result<Graph> {
    let mut shapes = Graph::default();
    for (document, source) in sources.iter().enumerate() {
        let meta = fs::symlink_metadata(&source.path)?;
        ensure!(
            meta.file_type().is_file(),
            "SHACL source must be a regular non-symlink file"
        );
        let bytes = fs::read(&source.path)?;
        ensure!(
            format!("{:x}", Sha256::digest(&bytes)) == source.expected_sha256,
            "SHACL source digest mismatch: {}",
            source.document_id
        );
        let format = match source.format.as_str() {
            "turtle" => RdfFormat::Turtle,
            "ntriples" => RdfFormat::NTriples,
            "trig" => RdfFormat::TriG,
            "nquads" => RdfFormat::NQuads,
            _ => anyhow::bail!("unsupported SHACL RDF source format"),
        };
        let mut parser = RdfParser::from_format(format);
        let mut blanks = std::collections::HashMap::new();
        let mut scope = |blank: oxrdf::BlankNode| {
            let next = blanks.len();
            blanks
                .entry(blank)
                .or_insert_with(|| {
                    oxrdf::BlankNode::new_unchecked(format!("shape{document}n{next}"))
                })
                .clone()
        };
        if let Some(base) = source.base_iri.as_deref() {
            parser = parser.with_base_iri(base)?;
        }
        for quad in parser.for_reader(bytes.as_slice()) {
            let quad =
                quad.with_context(|| format!("SHACL source parse failed: {}", source.document_id))?;
            let subject = match quad.subject {
                oxrdf::NamedOrBlankNode::BlankNode(blank) => scope(blank).to_string(),
                term => term.to_string(),
            };
            observe(document, &subject);
            shapes.triples.insert([
                subject,
                quad.predicate.to_string(),
                ontokiln_compiler::v4::scope_object(quad.object, &mut scope).to_string(),
            ]);
        }
    }
    Ok(shapes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rdf_graph::{RDF, SH, iri};
    use sha2::{Digest, Sha256};
    use std::fs;
    use tempfile::tempdir;

    #[test]
    fn rejected_derived_visits_do_not_mutate_the_set() {
        let first = ["<urn:s>", "<urn:p>", "<urn:a>"].map(|s| s.parse::<Term>().unwrap());
        let other = ["<urn:s>", "<urn:p>", "<urn:b>"].map(|s| s.parse::<Term>().unwrap());
        let mut seen = std::collections::HashSet::new();
        assert!(matches!(
            charge_derived(&mut seen, &first, 0, 1, 1),
            DerivedCharge::Accept(1, true)
        ));
        assert!(matches!(
            charge_derived(&mut seen, &other, 1, 1, 1),
            DerivedCharge::Rows
        ));
        assert!(matches!(
            charge_derived(&mut seen, &other, 1, 2, 1),
            DerivedCharge::Facts
        ));
        assert!(matches!(
            charge_derived(&mut seen, &first, u64::MAX - 1, u64::MAX, 1),
            DerivedCharge::Accept(u64::MAX, false)
        ));
        assert!(matches!(
            charge_derived(&mut seen, &other, u64::MAX, u64::MAX, 2),
            DerivedCharge::Overflow
        ));
        assert_eq!(seen, std::collections::HashSet::from([first]));
    }

    fn source(dir: &Path, name: &str, data: &str) -> Source {
        let path = dir.join(name);
        fs::write(&path, data).unwrap();
        Source {
            path,
            document_id: name.into(),
            format: "turtle".into(),
            expected_sha256: format!("{:x}", Sha256::digest(data.as_bytes())),
            base_iri: None,
        }
    }
    #[test]
    fn resident_engine_is_send_and_sync() {
        fn assert_thread_safe<T: Send + Sync>() {}
        assert_thread_safe::<OntologyEngine>();
    }

    #[test]
    fn concurrent_schema_changes_focus_and_derived_rows_are_request_local() {
        let dir = tempdir().unwrap();
        let (engine, _) = OntologyEngine::build(
            &[source(
                dir.path(),
                "data.ttl",
                "<urn:a> a <urn:A> . <urn:b> a <urn:B> .",
            )],
            "no-rules-v1",
            &[],
        )
        .unwrap();
        let configs = ["<urn:A>", "<urn:B>"].map(|class| Graph {
            triples: [
                [
                    "<urn:Shape>".into(),
                    iri(&format!("{RDF}type")),
                    iri(&format!("{SH}NodeShape")),
                ],
                [
                    "<urn:Shape>".into(),
                    iri(&format!("{SH}class")),
                    class.into(),
                ],
            ]
            .into_iter()
            .collect(),
        });
        let barrier = std::sync::Barrier::new(4);
        std::thread::scope(|scope| {
            for worker in 0..4 {
                let (engine, configs, barrier) = (&engine, &configs, &barrier);
                scope.spawn(move || {
                    barrier.wait();
                    for step in 0..8 {
                        let cfg = (worker + step) % 2;
                        let index = (worker / 2 + step / 2) % 2;
                        let focus = ["<urn:a>", "<urn:b>"][index];
                        let result = engine.validate(Some(&configs[cfg]), None, Some(focus), 16).unwrap();
                        assert_eq!(result["conforms"], cfg == index);
                        assert_eq!(result["report"]["coverage"][0]["focus_nodes"], json!([focus]));
                        let queries = [format!("CONSTRUCT {{ <urn:worker{worker}> <urn:p> <urn:out> }} WHERE {{ <urn:a> a <urn:A> }}")];
                        let ask = format!("ASK {{ <urn:worker{worker}> <urn:p> <urn:out> FILTER NOT EXISTS {{ <urn:worker{}> <urn:p> <urn:out> }} }}", (worker + 1) % 4);
                        let bytes = engine.query_with_derived(&ask, View::Closure,
                            &BTreeMap::new(), &BTreeMap::new(), &[], DerivedOptions {
                                queries: &queries, max_derived_facts: 1, max_intermediate_rows: 1,
                            }).unwrap();
                        assert_eq!(serde_json::from_slice::<Value>(&bytes).unwrap()["boolean"], true);
                        let plain = engine.query("ASK { ?s <urn:p> <urn:out> }", View::Closure).unwrap();
                        assert_eq!(serde_json::from_slice::<Value>(&plain).unwrap()["boolean"], false);
                    }
                });
            }
        });
    }

    #[test]
    fn build_save_reload_and_query_completed_rdfs() {
        let dir = tempdir().unwrap();
        let rdf = concat!(
            "<urn:Dog> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Animal> .\n",
            "<urn:Animal> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Life> .\n",
            "<urn:Fido> a <urn:Dog> .\n"
        );
        let (engine, stats) = OntologyEngine::build(
            &[source(dir.path(), "data.ttl", rdf)],
            "rdfs-supported-v1",
            &[],
        )
        .unwrap();
        assert!(stats.inferred_facts >= 2);
        let query = "ASK WHERE { <urn:Fido> a <urn:Life> }";
        let before = engine.query(query, View::Closure).unwrap();
        let parsed: Value = serde_json::from_slice(&before).unwrap();
        assert_eq!(parsed["boolean"], true);
        let path = dir.path().join("reasoned.pack");
        engine.save_pack(&path).unwrap();
        assert_eq!(before, engine.query(query, View::Closure).unwrap());
        let restored = OntologyEngine::load_pack(&path).unwrap();
        assert_eq!(before, restored.query(query, View::Closure).unwrap());
        let (a, b) = (engine.pack(), restored.pack());
        assert_eq!(a.terms(), b.terms());
        assert_eq!(a.metadata(), b.metadata());
        assert_eq!(a.quad_count(), b.quad_count());
        for row in 0..a.quad_count() {
            assert_eq!(a.quad(row), b.quad(row));
            assert_eq!(a.is_asserted(row), b.is_asserted(row));
            assert_eq!(a.sources(row), b.sources(row));
        }
        let explicit = restored.query(query, View::Asserted).unwrap();
        assert_eq!(explicit, engine.query(query, View::Asserted).unwrap());
        assert_eq!(
            serde_json::from_slice::<Value>(&explicit).unwrap()["boolean"],
            false
        );
    }
    #[test]
    fn completed_producer_manifest_rejects_reencoded_pack_missing_entailment() {
        let dir = tempdir().unwrap();
        let rdf = concat!(
            "<urn:Dog> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Animal> .\n",
            "<urn:Fido> a <urn:Dog> .\n"
        );
        let (engine, stats) = OntologyEngine::build(
            &[source(dir.path(), "data.ttl", rdf)],
            "rdfs-supported-v1",
            &[],
        )
        .unwrap();
        assert_eq!(stats.inferred_facts, 1);
        let ask = "ASK { <urn:Fido> a <urn:Animal> }";
        let answer = |e: &OntologyEngine| {
            let response: Value =
                serde_json::from_slice(&e.query(ask, View::Closure).unwrap()).unwrap();
            response["boolean"].as_bool().unwrap()
        };
        let good = dir.path().join("closed.pack");
        engine.save_pack(&good).unwrap();
        let manifest = serde_json::to_value(
            crate::artifact::describe_pack(&good, &crate::identity::kernel()).unwrap(),
        )
        .unwrap();
        assert!(answer(
            &OntologyEngine::load_pack_with_manifest(&good, &manifest).unwrap()
        ));

        // Re-encode only the asserted statements. All Pack structural checks
        // and the body's new SHA-256 succeed, with the original completion bit.
        let pack = engine.pack();
        let statements = || pack.statements().filter(|r| r.asserted).collect();
        let incomplete = dir.path().join("incomplete.pack");
        PackV4::from_statements(pack.terms().to_vec(), statements(), pack.metadata().clone())
            .unwrap()
            .save(&incomplete)
            .unwrap();
        let structural = PackV4::load(&incomplete).unwrap();
        assert_eq!(structural.metadata(), pack.metadata());
        assert!(structural.statements().all(|s| s.asserted));
        assert_eq!(structural.quad_count() + 1, pack.quad_count());
        assert!(OntologyEngine::load_pack_with_manifest(&incomplete, &manifest).is_err());

        let mut metadata = pack.metadata().clone();
        metadata.fixpoint_reached = false;
        let unmarked =
            PackV4::from_statements(pack.terms().to_vec(), statements(), metadata).unwrap();
        assert!(OntologyEngine::from_pack(unmarked).is_err());
    }

    #[test]
    fn construct_asset_executes_without_mutating_pack() {
        let dir = tempdir().unwrap();
        let input = source(dir.path(), "data.ttl", "<urn:s> <urn:p> <urn:o> .");
        let (engine, _) = OntologyEngine::build(&[input], "no-rules-v1", &[]).unwrap();
        let before = engine.pack().quad_count();
        let construct = "CONSTRUCT { <urn:derived> <urn:p> ?o } WHERE { <urn:s> <urn:p> ?o }";
        let result = engine.derived_query(construct, View::Closure).unwrap();
        let value = String::from_utf8(result).unwrap();
        assert!(value.contains("<urn:derived> <urn:p> <urn:o>"));
        assert_eq!(engine.pack().quad_count(), before);
        let ask = "ASK { <urn:derived> <urn:p> <urn:o> }";
        let response = engine.query(ask, View::Closure).unwrap();
        let response: Value = serde_json::from_slice(&response).unwrap();
        assert_eq!(response["boolean"], false);
    }

    #[test]
    fn derived_chain_is_request_local_and_immutable() {
        let dir = tempdir().unwrap();
        let (engine, _) = OntologyEngine::build(
            &[source(dir.path(), "input.ttl", "<urn:s> <urn:p> <urn:o> .")],
            "no-rules-v1",
            &[],
        )
        .unwrap();
        let before = engine.pack().quad_count();
        let derived = vec![
            "CONSTRUCT { <urn:d> <urn:p> ?o } WHERE { <urn:s> <urn:p> ?o }".into(),
            "CONSTRUCT { <urn:e> <urn:p> ?o } WHERE { <urn:d> <urn:p> ?o }".into(),
        ];
        let q = "ASK { <urn:e> <urn:p> <urn:o> }";
        let result = engine
            .query_with_derived(
                q,
                View::Closure,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &[],
                DerivedOptions {
                    queries: &derived,
                    max_derived_facts: 10,
                    max_intermediate_rows: 10,
                },
            )
            .unwrap();
        let answer: Value = serde_json::from_slice(&result).unwrap();
        assert_eq!(answer["boolean"], true);
        let unchanged: Value =
            serde_json::from_slice(&engine.query(q, View::Closure).unwrap()).unwrap();
        assert_eq!(unchanged["boolean"], false);
        assert_eq!(engine.pack().quad_count(), before);
        assert!(
            engine
                .query_with_derived(
                    q,
                    View::Closure,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    &[],
                    DerivedOptions {
                        queries: &derived,
                        max_derived_facts: 1,
                        max_intermediate_rows: 10
                    },
                )
                .is_err()
        );
    }

    #[test]
    fn select_spo_overlay_supports_duplicate_rows_without_duplicate_facts() {
        let dir = tempdir().unwrap();
        let (engine, _) = OntologyEngine::build(
            &[source(dir.path(), "input.ttl", "<urn:s> <urn:p> <urn:o> .")],
            "no-rules-v1",
            &[],
        )
        .unwrap();
        let queries=vec![
            "SELECT ?s ?p ?o WHERE { VALUES (?s ?p ?o) { (<urn:d> <urn:p> <urn:o>) (<urn:d> <urn:p> <urn:o>) } }".to_string()
        ];
        let q = "ASK { <urn:d> <urn:p> <urn:o> }";
        assert!(
            engine
                .query_with_derived(
                    q,
                    View::Closure,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    &[],
                    DerivedOptions {
                        queries: &queries,
                        max_derived_facts: 1,
                        max_intermediate_rows: 1
                    },
                )
                .is_err()
        );
        let value = engine
            .query_with_derived(
                q,
                View::Closure,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &[],
                DerivedOptions {
                    queries: &queries,
                    max_derived_facts: 1,
                    max_intermediate_rows: 2,
                },
            )
            .unwrap();
        let reply: Value = serde_json::from_slice(&value).unwrap();
        assert_eq!(reply["boolean"], true);
    }

    #[test]
    fn external_pack_validation_defers_graph_until_sparql() {
        let dir = tempdir().unwrap();
        let data = r#"<urn:s> a <urn:Child> .
            <urn:Child> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Parent> ."#;
        let (engine, _) = OntologyEngine::build(
            &[source(dir.path(), "data.ttl", data)],
            "rdfs-supported-v1",
            &[],
        )
        .unwrap();
        // Only the inferred type satisfies the local path and the SELECT.
        let local = source(
            dir.path(),
            "local.ttl",
            &format!(
                r#"@prefix sh: <{SH}> .
                <urn:Shape> a sh:NodeShape ; sh:targetClass <urn:Parent> ;
                  sh:property [ sh:path <{RDF}type> ; sh:hasValue <urn:Parent> ] ."#
            ),
        );
        let check = |focus| {
            engine
                .validate_shape_sources(std::slice::from_ref(&local), None, focus, 64)
                .unwrap()
        };
        let cold = check(Some("<urn:s>"));
        assert_eq!(cold["conforms"], true);
        assert_eq!(cold["report"]["target_count"], 1);
        assert_eq!(check(None), cold);
        assert!(engine.validation_graph.get().is_none());
        assert!(engine.native_graph.get().is_none());

        let query = source(
            dir.path(),
            "query.ttl",
            &format!(
                r#"@prefix sh: <{SH}> .
                <urn:QueryShape> a sh:NodeShape ; sh:targetNode <urn:s> ;
                  sh:sparql [ sh:select "SELECT $this WHERE {{ $this a <urn:Parent> }}" ] ."#
            ),
        );
        let validate_query = || {
            engine
                .validate_shape_sources(std::slice::from_ref(&query), None, None, 64)
                .unwrap()
        };
        let report = validate_query();
        assert_eq!(report["conforms"], false);
        assert_eq!(report["violations"], 1);
        assert!(engine.native_graph.get().is_none());
        assert_eq!(check(Some("<urn:s>")), cold);
        assert_eq!(validate_query(), report);
        assert!(engine.validation_graph.get().is_none());
        assert!(engine.native_graph.get().is_none());

        let standalone = Graph {
            triples: BTreeSet::from([["<urn:s>".into(), "<urn:p>".into(), "<urn:o>".into()]]),
        };
        assert_eq!(
            standalone
                .select_focus("SELECT $this WHERE { $this <urn:p> <urn:o> }", "<urn:s>")
                .unwrap()
                .len(),
            1
        );
    }

    #[test]
    fn embedded_shapes_with_value_local_constraints_keep_the_graph_unbuilt() {
        let dir = tempdir().unwrap();
        let data = format!(
            r#"@prefix sh: <{SH}> .
            <urn:Shape> a sh:NodeShape ; sh:targetNode <urn:s> ;
              sh:property [ sh:path <urn:p> ; sh:hasValue <urn:missing> ] ."#
        );
        let (engine, _) =
            OntologyEngine::build(&[source(dir.path(), "data.ttl", &data)], "no-rules-v1", &[])
                .unwrap();
        assert!(engine.validation_graph.get().is_none());
        let report = engine.validate(None, None, None, 64).unwrap();
        assert_eq!(report["violations"], 1);
        assert!(engine.validation_graph.get().is_none());
        assert!(engine.native_graph.get().is_none());
        assert_eq!(engine.validate(None, None, None, 64).unwrap(), report);
    }

    #[test]
    fn embedded_class_builds_the_native_union_without_a_string_graph() {
        let dir = tempdir().unwrap();
        let text = format!(
            r#"@prefix sh: <{SH}> .
            @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
            <urn:kind> rdfs:subPropertyOf <{RDF}type> .
            <urn:good> <urn:kind> <urn:Required> .
            <urn:g1> {{ <urn:good> <urn:p> <urn:focus> . <urn:bad> <urn:p> <urn:focus> . }}
            <urn:g2> {{ <urn:good> <urn:p> <urn:focus> . }}
            <urn:Shape> sh:targetNode <urn:focus> ;
              sh:property [ sh:path [ sh:inversePath <urn:p> ] ; sh:class <urn:Required> ] ."#
        );
        let mut input = source(dir.path(), "data.trig", &text);
        input.format = "trig".to_owned();
        let (engine, _) = OntologyEngine::build(&[input], "rdfs-supported-v1", &[]).unwrap();
        let path = dir.path().join("embedded-class.pack");
        engine.save_pack(&path).unwrap();
        let loaded = OntologyEngine::load_pack(&path).unwrap();
        for instance in [&engine, &loaded] {
            let report = instance.validate(None, None, None, 64).unwrap();
            assert_eq!(report["violations"], 1, "{report}");
            let violation = &report["report"]["violations"][0];
            assert_eq!(violation["value"], "urn:bad", "{report}");
            assert_eq!(
                violation["source_constraint_component"],
                "http://www.w3.org/ns/shacl#ClassConstraintComponent"
            );
            assert!(instance.validation_graph.get().is_none());
            assert!(instance.native_graph.get().is_some());
            assert_eq!(instance.validate(None, None, None, 64).unwrap(), report);
        }
    }

    #[test]
    fn embedded_class_projection_matches_full_graph_with_and_without_inference() {
        let dir = tempdir().unwrap();
        let text = format!(
            r#"@prefix sh: <{SH}> .
            @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
            <urn:Root> sh:targetNode <urn:focus> ;
              sh:property <urn:ClassPath> .
            <urn:ClassPath> sh:path <urn:p> ; sh:class <urn:Required> ; sh:minCount 5 .
            <urn:ClassNode> sh:targetNode <urn:child>, <urn:chain>, "text" ; sh:class <urn:Required> .
            <urn:Warm> sh:targetNode <urn:focus> ; sh:closed true .
            <urn:g1> {{
              <urn:focus> <urn:p> <urn:child>, <urn:chain>, <urn:inferred>, _:b, "text" .
              <urn:child> a <urn:Middle> .
              _:b a <urn:Required> .
              <urn:Middle> rdfs:subClassOf <urn:Required> .
            }}
            <urn:g2> {{
              <urn:focus> <urn:p> <urn:child> .
              <urn:child> a <urn:Middle> .
            }}
            <urn:chain> a <urn:Bottom> .
            <urn:Bottom> rdfs:subClassOf <urn:Between> .
            <urn:Between> rdfs:subClassOf <urn:Required> .
            <urn:kind> rdfs:subPropertyOf <{RDF}type> .
            <urn:inferred> <urn:kind> <urn:Required> ."#
        );
        let mut input = source(dir.path(), "data.trig", &text);
        input.format = "trig".to_owned();
        let selected = |name: &str| BTreeSet::from([format!("<urn:{name}>")]);
        for (profile, expected) in [("no-rules-v1", [3, 2]), ("rdfs-supported-v1", [1, 1])] {
            let (engine, _) =
                OntologyEngine::build(std::slice::from_ref(&input), profile, &[]).unwrap();
            let validate = |root| {
                engine
                    .validate(None, Some(&selected(root)), None, 64)
                    .unwrap()
            };
            let reports = [validate("Root"), validate("ClassNode")];
            for (report, count) in reports.iter().zip(expected) {
                assert_eq!(report["violations"], count, "{report}");
            }
            assert!(engine.validation_graph.get().is_none());
            assert!(engine.native_graph.get().is_none());
            validate("Warm");
            assert!(engine.native_graph.get().is_some());
            assert_eq!([validate("Root"), validate("ClassNode")], reports);
        }
    }

    #[test]
    fn embedded_class_projection_falls_back_after_the_combined_physical_limit() {
        use std::fmt::Write as _;

        let dir = tempdir().unwrap();
        let mut text = format!(
            r#"@prefix sh: <{SH}> .
            @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
            <urn:Root> sh:targetNode <urn:node> ; sh:class <urn:Required> .
            <urn:extra> {{ <urn:Actual> rdfs:subClassOf <urn:Required> . }}
            "#
        );
        for i in 0..2048 {
            writeln!(
                text,
                "<urn:g{i}> {{ <urn:node> a <urn:Actual> . <urn:Actual> rdfs:subClassOf <urn:Required> . }}"
            )
            .unwrap();
        }
        let mut input = source(dir.path(), "wide.trig", &text);
        input.format = "trig".to_owned();
        let (engine, _) = OntologyEngine::build(&[input], "no-rules-v1", &[]).unwrap();
        let report = engine.validate(None, None, None, 64).unwrap();
        assert_eq!(report["violations"], 0, "{report}");
        assert!(engine.native_graph.get().is_some());
        assert!(engine.validation_graph.get().is_none());
    }

    #[test]
    fn validation_graph_retains_inferred_facts() {
        let dir = tempdir().unwrap();
        let rdf = concat!(
            "<urn:Sub> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Base> .\n",
            "<urn:item> a <urn:Sub> .\n",
        );
        let (engine, _) = OntologyEngine::build(
            &[source(dir.path(), "data.ttl", rdf)],
            "rdfs-supported-v1",
            &[],
        )
        .unwrap();
        let graph = engine.data_graph();
        let rdf_type = iri(&format!("{RDF}type"));
        assert!(graph.has("<urn:item>", &rdf_type, "<urn:Sub>"));
        assert!(graph.has("<urn:item>", &rdf_type, "<urn:Base>"));
    }

    #[test]
    fn embedded_graph_stop_leaves_the_unbuilt_cache_for_retry() {
        use std::fmt::Write as _;

        let dir = tempdir().unwrap();
        let mut data = format!(
            r#"@prefix sh: <{SH}> .
            <urn:Shape> a sh:NodeShape ; sh:targetNode <urn:s> ;
              sh:property [ sh:path <urn:p> ; sh:hasValue <urn:missing> ] ."#
        );
        for i in 0..300 {
            writeln!(data, "<urn:node:{i}> <urn:p> <urn:o> .").unwrap();
        }
        let (engine, _) =
            OntologyEngine::build(&[source(dir.path(), "data.ttl", &data)], "no-rules-v1", &[])
                .unwrap();
        for stop_at in [2, 3] {
            let options = controlled::Options::default();
            let reply = ontokiln_reasoner::v4::controlled::Execution::run(&options, |scope| {
                engine.validation_graph.get_or_build(Some(scope), || {
                    let mut checks = 0;
                    build_validation_graph(
                        engine.pack(),
                        Some(|| {
                            checks += 1;
                            if checks == stop_at {
                                options.cancellation.cancel();
                            }
                            scope.check()
                        }),
                    )
                })?;
                Ok(vec![])
            });
            assert_eq!(reply.report.status, controlled::Status::Cancelled);
            assert!(reply.answer.is_none());
            assert!(engine.validation_graph.get().is_none());
        }
        let retry = controlled::validate(
            &engine,
            None,
            None,
            None,
            64,
            &controlled::Options::default(),
        );
        assert_eq!(retry.report.status, controlled::Status::Complete);
        let report: Value = serde_json::from_slice(&retry.answer.unwrap()).unwrap();
        assert_eq!(report["violations"], 1);
        assert!(engine.validation_graph.get().is_none());
        assert_eq!(engine.validate(None, None, None, 64).unwrap(), report);
    }

    #[test]
    fn full_shacl_core_runs_on_memory_pack() {
        let dir = tempdir().unwrap();
        let (engine, _) = OntologyEngine::build(
            &[source(
                dir.path(),
                "data.ttl",
                "<urn:person> <urn:age> \"42\" .",
            )],
            "no-rules-v1",
            &[],
        )
        .unwrap();
        let shapes = Graph {
            triples: [
                [
                    "<urn:Shape>".into(),
                    iri(&format!("{RDF}type")),
                    iri(&format!("{SH}NodeShape")),
                ],
                [
                    "<urn:Shape>".into(),
                    iri(&format!("{SH}targetNode")),
                    "<urn:person>".into(),
                ],
                [
                    "<urn:Shape>".into(),
                    iri(&format!("{SH}property")),
                    "_:p0".into(),
                ],
                [
                    "_:p0".into(),
                    iri(&format!("{SH}path")),
                    "<urn:name>".into(),
                ],
                [
                    "_:p0".into(),
                    iri(&format!("{SH}minCount")),
                    "\"1\"^^<http://www.w3.org/2001/XMLSchema#integer>".into(),
                ],
            ]
            .into_iter()
            .collect(),
        };
        let result = engine.validate(Some(&shapes), None, None, 64).unwrap();
        assert_eq!(result["checked_shapes"], 1);
        assert_eq!(result["conforms"], false);
        assert!(result["violations"].as_u64().unwrap() > 0);
        // Cardinality alone needs only the selected predicate at this focus.
        assert!(engine.native_graph.get().is_none());
        // Value-local components must not trigger a full copy either.
        let mut mixed = shapes.clone();
        mixed.triples.insert([
            "_:p0".into(),
            iri(&format!("{SH}nodeKind")),
            iri(&format!("{SH}IRI")),
        ]);
        assert_eq!(
            result,
            engine.validate(Some(&mixed), None, None, 64).unwrap()
        );
        assert!(engine.native_graph.get().is_none());
        // Class membership needs triples about the object. Even with no
        // property values the conservative route must still be available.
        mixed.triples.insert([
            "_:p0".into(),
            iri(&format!("{SH}class")),
            "<urn:Expected>".into(),
        ]);
        assert_eq!(
            result,
            engine.validate(Some(&mixed), None, None, 64).unwrap()
        );
        // Rudof can consume the Pack union without materializing a second graph.
        assert!(engine.validation_graph.get().is_none());
        assert!(engine.native_graph.get().is_some());
        let native_ptr = engine.native_graph.get().unwrap() as *const _;
        assert_eq!(
            result,
            engine.validate(Some(&shapes), None, None, 64).unwrap()
        );
        assert_eq!(
            native_ptr,
            engine.native_graph.get().unwrap() as *const _,
            "SHACL rebuilt the resident native graph"
        );
    }
    #[test]
    fn shacl_combines_targets_on_closure_and_explicit_focus_overrides_them() {
        let dir = tempdir().unwrap();
        let data = r#"@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
            <urn:a> a <urn:Child> . <urn:Child> rdfs:subClassOf <urn:Class> .
            <urn:b> a <urn:Shape> .
            <urn:c> <urn:p> <urn:d> . <urn:p> rdfs:subPropertyOf <urn:q> .
            <urn:h> a <urn:Class> . <urn:e> <urn:r> <urn:e> ."#;
        let (engine, _) = OntologyEngine::build(
            &[source(dir.path(), "data.ttl", data)],
            "rdfs-supported-v1",
            &[],
        )
        .unwrap();
        let shapes = format!(
            r#"@prefix sh: <{SH}> .
            <urn:Shape> a sh:NodeShape, <http://www.w3.org/2000/01/rdf-schema#Class> ;
              sh:targetNode <urn:f>, <urn:h> ;
              sh:targetClass <urn:Class> ;
              sh:targetSubjectsOf <urn:p> ;
              sh:targetObjectsOf <urn:q> ;
              sh:target [ a sh:SPARQLTarget ; sh:select "SELECT ?this WHERE {{ ?this <urn:r> ?this }}" ] ."#
        );
        let shapes = [source(dir.path(), "shape.ttl", &shapes)];
        let check = |focus| {
            engine
                .validate_shape_sources(&shapes, None, focus, 64)
                .unwrap()
        };
        let all = check(None);
        assert_eq!(
            all["report"]["coverage"][0]["focus_nodes"],
            json!([
                "<urn:a>", "<urn:b>", "<urn:c>", "<urn:d>", "<urn:e>", "<urn:f>", "<urn:h>"
            ])
        );
        assert_eq!(all["report"]["target_count"], 7);
        let one = check(Some("<urn:g>"));
        assert_eq!(
            one["report"]["coverage"][0]["focus_nodes"],
            json!(["<urn:g>"])
        );
        assert_eq!(one["report"]["target_count"], 1);
        let unknown = BTreeSet::from(["<urn:missing>".to_owned()]);
        assert!(
            engine
                .validate_shape_sources(&shapes, Some(&unknown), Some("<urn:g>"), 64)
                .is_err()
        );
        let invalid = [source(
            dir.path(),
            "bad.ttl",
            &format!("@prefix sh: <{SH}> . <urn:Shape> a sh:NodeShape ; sh:target <urn:missing> ."),
        )];
        assert!(
            engine
                .validate_shape_sources(&invalid, None, None, 64)
                .is_err()
        );
        assert!(
            engine
                .validate_shape_sources(&invalid, None, Some("<urn:g>"), 64)
                .is_ok()
        );
    }

    #[test]
    fn validation_summary_counts_shape_focus_pairs_and_preserves_empty_shapes() {
        let dir = tempdir().unwrap();
        let (engine, _) = OntologyEngine::build(
            &[source(dir.path(), "data.ttl", "<urn:p> <urn:q> <urn:r> .")],
            "no-rules-v1",
            &[],
        )
        .unwrap();
        let shapes = format!(
            "@prefix sh: <{SH}> .
            <urn:c> a sh:NodeShape ; sh:targetNode <urn:p> .
            <urn:b> a sh:NodeShape .
            <urn:a> a sh:NodeShape ; sh:targetNode <urn:p> ; sh:targetSubjectsOf <urn:q> ."
        );
        let report = engine
            .validate_shape_sources(&[source(dir.path(), "shapes.ttl", &shapes)], None, None, 64)
            .unwrap();
        assert_eq!(report["checked_shapes"], 3);
        assert_eq!(report["violations"], 0);
        assert_eq!(report["conforms"], true);
        assert_eq!(report["report"]["conforms"], true);
        assert_eq!(report["report"]["violations"], json!([]));
        assert_eq!(report["report"]["target_count"], 2);
        assert_eq!(
            report["report"]["coverage"],
            json!([
                {"shape":"urn:a","target_count":1,"focus_nodes":["<urn:p>"]},
                {"shape":"urn:b","target_count":0,"focus_nodes":[]},
                {"shape":"urn:c","target_count":1,"focus_nodes":["<urn:p>"]}
            ])
        );
    }

    #[test]
    fn external_shapes_are_loaded_and_digest_checked() {
        let dir = tempdir().unwrap();
        let (engine, _) = OntologyEngine::build(
            &[source(
                dir.path(),
                "data.ttl",
                "<urn:person> <urn:age> \"42\" .",
            )],
            "no-rules-v1",
            &[],
        )
        .unwrap();
        let shapes = format!(
            "<urn:Shape> a <{SH}NodeShape> .\n\
             <urn:Shape> <{SH}targetNode> <urn:person> .\n\
             <urn:Shape> <{SH}property> _:p .\n\
             _:p <{SH}path> <urn:name> .\n\
             _:p <{SH}minCount> 1 .\n"
        );
        let spec = source(dir.path(), "shape.ttl", &shapes);
        let result = engine
            .validate_shape_sources(std::slice::from_ref(&spec), None, None, 64)
            .unwrap();
        assert_eq!(result["conforms"], false);
        assert_eq!(result["checked_shapes"], 1);
        assert!(result["violations"].as_u64().unwrap() > 0);
        fs::write(&spec.path, "<urn:changed> <urn:p> <urn:o> .").unwrap();
        assert!(
            engine
                .validate_shape_sources(&[spec], None, None, 64)
                .is_err()
        );
    }

    #[test]
    fn empty_shacl_selection_means_no_checks() {
        let dir = tempdir().unwrap();
        let (engine, _) = OntologyEngine::build(
            &[source(dir.path(), "data.ttl", "<urn:s> <urn:p> <urn:o> .")],
            "no-rules-v1",
            &[],
        )
        .unwrap();
        let selected = BTreeSet::new();
        let result = engine.validate(None, Some(&selected), None, 64).unwrap();
        assert_eq!(result["checked_shapes"], 0);
        assert_eq!(result["conforms"], true);
    }
}
