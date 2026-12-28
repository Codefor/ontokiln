//! RDF graph navigation for standard constraints; no domain vocabulary or pack metadata.
use anyhow::{Result, ensure};
use ontokiln_reasoner::v4::controlled::Execution;
use oxrdf::Term;
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// Resource exhaustion during SHACL evaluation, distinct from invalid RDF or Shapes.
#[derive(Debug)]
pub(crate) struct ShaclBudgetExceeded(pub(crate) &'static str);

impl std::fmt::Display for ShaclBudgetExceeded {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.0)
    }
}

impl std::error::Error for ShaclBudgetExceeded {}

pub const RDF: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
pub const RDFS: &str = "http://www.w3.org/2000/01/rdf-schema#";
// Compile frequently probed SHACL predicate keys once, including the
// N-Triples delimiters used by Graph. Keep one namespace spelling.
macro_rules! sh_iri {
    () => {
        "http://www.w3.org/ns/shacl#"
    };
    ($local:literal) => {
        concat!("<", $crate::rdf_graph::sh_iri!(), $local, ">")
    };
}
pub(crate) use sh_iri;
pub const SH: &str = sh_iri!();
pub fn iri(s: &str) -> String {
    format!("<{s}>")
}
pub fn value(s: &str) -> String {
    match s.parse::<Term>() {
        Ok(Term::NamedNode(n)) => n.as_str().into(),
        Ok(Term::BlankNode(n)) => format!("_:{}", n.as_str()),
        Ok(Term::Literal(l)) => l.value().into(),
        _ => s.into(),
    }
}
#[derive(Clone, Default)]
pub struct Graph {
    pub triples: BTreeSet<[String; 3]>,
}
type BoundQueryResult = (Option<bool>, Vec<BTreeMap<String, Term>>);
impl Graph {
    pub fn scan(&self) -> BTreeSet<[String; 3]> {
        self.triples.clone()
    }
    pub fn objects(&self, s: &str, p: &str) -> BTreeSet<String> {
        self.object_terms(s, p).map(str::to_owned).collect()
    }
    pub fn object_terms<'a>(&'a self, s: &'a str, p: &'a str) -> impl Iterator<Item = &'a str> {
        self.triples
            .range([s.to_owned(), p.to_owned(), String::new()]..)
            .take_while(move |t| t[0] == s && t[1] == p)
            .map(|t| t[2].as_str())
    }
    pub fn outgoing<'a>(&'a self, s: &'a str) -> impl Iterator<Item = &'a [String; 3]> {
        self.triples
            .range([s.to_owned(), String::new(), String::new()]..)
            .take_while(move |t| t[0] == s)
    }
    /// Borrow one reverse index for a validation; never copy the graph's terms.
    /// The immutable borrow prevents mutation from invalidating its row references.
    pub fn indexed(&self) -> IndexedGraph<'_> {
        IndexedGraph {
            graph: self,
            spo: None,
            pos: OnceCell::new(),
        }
    }
    pub fn subjects(&self, p: &str, o: &str) -> BTreeSet<String> {
        self.triples
            .iter()
            .filter(|t| t[1] == p && t[2] == o)
            .map(|t| t[0].clone())
            .collect()
    }
    pub fn has(&self, s: &str, p: &str, o: &str) -> bool {
        self.triples
            .contains(&[s.to_owned(), p.to_owned(), o.to_owned()])
    }
    pub fn has_type(&self, s: &str, class: &str) -> bool {
        let mut pending = self
            .objects(s, &iri(&format!("{RDF}type")))
            .into_iter()
            .collect::<Vec<_>>();
        let mut seen = HashSet::new();
        while let Some(t) = pending.pop() {
            if t == class {
                return true;
            }
            if seen.insert(t.clone()) {
                pending.extend(self.objects(&t, &iri(&format!("{RDFS}subClassOf"))));
            }
        }
        false
    }
    pub fn one(&self, s: &str, p: &str) -> Result<String> {
        let values = self.objects(s, p);
        ensure!(values.len() == 1, "Expected one value for {p}");
        Ok(values.into_iter().next().expect("one value"))
    }
    pub fn nt(&self) -> String {
        self.triples
            .iter()
            .map(|t| format!("{} {} {} .\n", t[0], t[1], t[2]))
            .collect()
    }
    pub fn select_focus(&self, text: &str, focus: &str) -> Result<Vec<BTreeMap<String, Term>>> {
        self.prepare_queries()?.select_focus(text, focus)
    }
    pub fn query_bindings(
        &self,
        text: &str,
        bindings: &BTreeMap<String, String>,
    ) -> Result<BoundQueryResult> {
        self.prepare_queries()?.query_bindings(text, bindings)
    }
    pub fn prepare_queries(&self) -> Result<PreparedQueries<'_>> {
        Ok(PreparedQueries::new(GraphSource::Ready(self), None))
    }
    fn query_dataset(&self) -> Result<oxrdf::Dataset> {
        struct TripleReader<I>(I);
        impl<I: Iterator<Item = u8>> std::io::Read for TripleReader<I> {
            fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
                let mut count = 0;
                for (slot, byte) in buffer.iter_mut().zip(self.0.by_ref()) {
                    *slot = byte;
                    count += 1;
                }
                Ok(count)
            }
        }
        let input = TripleReader(
            self.triples
                .iter()
                .flat_map(|t| format!("{} {} {} .\n", t[0], t[1], t[2]).into_bytes()),
        );
        let mut dataset = oxrdf::Dataset::new();
        for quad in oxigraph::io::RdfParser::from_format(oxigraph::io::RdfFormat::NTriples)
            .for_reader(input)
        {
            dataset.insert(&quad?);
        }
        Ok(dataset)
    }
}

/// SPO stays in the canonical set; POS is a sorted vector of borrowed rows.
/// Its memory cost is one pointer per triple, independent of RDF term length.
pub struct IndexedGraph<'a> {
    graph: &'a Graph,
    spo: Option<Vec<&'a [String; 3]>>,
    pos: OnceCell<Vec<&'a [String; 3]>>,
}
impl std::ops::Deref for IndexedGraph<'_> {
    type Target = Graph;

    fn deref(&self) -> &Self::Target {
        self.graph
    }
}
impl<'a> IndexedGraph<'a> {
    /// External shape definitions are looked up repeatedly at every focus.
    /// Borrow the canonical SPO order once so misses need no owned range keys.
    /// Do not allocate a row index over the data Pack or embedded shapes.
    pub(crate) fn with_spo(mut self) -> Self {
        self.spo = Some(self.graph.triples.iter().collect());
        self
    }

    pub fn object_terms<'s>(&'s self, s: &'s str, p: &'s str) -> impl Iterator<Item = &'s str> {
        let mut fallback = None;
        let mut rows = if let Some(index) = &self.spo {
            let start = index.partition_point(|t| (t[0].as_str(), t[1].as_str()) < (s, p));
            &index[start..]
        } else {
            fallback = Some(self.graph.object_terms(s, p));
            &[][..]
        };
        std::iter::from_fn(move || {
            if let Some(iter) = &mut fallback {
                return iter.next();
            }
            let (head, tail) = rows.split_first()?;
            if head[0] != s || head[1] != p {
                return None;
            }
            rows = tail;
            Some(head[2].as_str())
        })
    }

    pub fn objects(&self, s: &str, p: &str) -> BTreeSet<String> {
        self.object_terms(s, p).map(str::to_owned).collect()
    }

    fn pos(&self) -> &[&'a [String; 3]] {
        self.pos.get_or_init(|| {
            let mut rows = self.graph.triples.iter().collect::<Vec<_>>();
            rows.sort_unstable_by(|a, b| (&a[1], &a[2], &a[0]).cmp(&(&b[1], &b[2], &b[0])));
            rows
        })
    }
    pub fn subjects(&self, p: &str, o: &str) -> BTreeSet<String> {
        let pos = self.pos();
        let start = pos.partition_point(|t| (t[1].as_str(), t[2].as_str()) < (p, o));
        pos[start..]
            .iter()
            .take_while(|t| t[1] == p && t[2] == o)
            .map(|t| t[0].clone())
            .collect()
    }
    pub fn with_predicate(&self, p: &str) -> impl Iterator<Item = &'a [String; 3]> {
        let pos = self.pos();
        let start = pos.partition_point(|t| t[1].as_str() < p);
        let end = pos.partition_point(|t| t[1].as_str() <= p);
        pos[start..end].iter().copied()
    }
    /// SHACL instances include all transitive subclasses, including cycles.
    pub fn instances_of(&self, class: &str) -> BTreeSet<String> {
        let rdf_type = iri(&format!("{RDF}type"));
        let subclass = iri(&format!("{RDFS}subClassOf"));
        let mut pending = vec![class.to_owned()];
        let mut seen = HashSet::new();
        let mut instances = BTreeSet::new();
        while let Some(class) = pending.pop() {
            if seen.insert(class.clone()) {
                instances.extend(self.subjects(&rdf_type, &class));
                pending.extend(self.subjects(&subclass, &class));
            }
        }
        instances
    }
}

/// Keep the immutable closure behind the Engine's OnceLock until a consumer
/// actually requests triples. Planning a SELECT does not require a dataset.
#[derive(Clone, Copy)]
pub(crate) enum GraphSource<'a> {
    Ready(&'a Graph),
    Resident(&'a crate::engine::OntologyEngine),
    Embedded(&'a crate::engine::OntologyEngine),
}
impl<'a> GraphSource<'a> {
    fn get(self) -> &'a Graph {
        self.in_scope(None).expect("validated Pack data graph")
    }

    pub(crate) fn in_scope(self, scope: Option<&Execution<'_>>) -> Result<&'a Graph> {
        match self {
            Self::Ready(g) => Ok(g),
            Self::Resident(engine) | Self::Embedded(engine) => {
                engine.validation_shape_graph(None, scope)
            }
        }
    }
}

/// Indexed access and the graph, when needed, share the same data source.
pub(crate) enum ValidationData<'a> {
    Memory(IndexedGraph<'a>),
    Pack {
        pack: &'a ontokiln_pack::v4::PackV4,
        graph: GraphSource<'a>,
    },
}

impl ValidationData<'_> {
    pub(crate) fn graph(&self, scope: Option<&Execution<'_>>) -> Result<&Graph> {
        match self {
            Self::Memory(graph) => Ok(graph.graph),
            Self::Pack { graph, .. } => graph.in_scope(scope),
        }
    }

    pub(crate) fn prepare_queries(&self) -> Result<PreparedQueries<'_>> {
        match self {
            Self::Memory(g) => g.graph.prepare_queries(),
            Self::Pack { pack, graph } => Ok(PreparedQueries::new(*graph, Some(pack))),
        }
    }

    pub(crate) fn visit_outgoing(
        &self,
        subject: &str,
        scope: Option<&Execution<'_>>,
        mut visit: impl FnMut(&str, &str) -> Result<()>,
    ) -> Result<()> {
        match self {
            Self::Memory(graph) => {
                for [_, predicate, object] in graph.outgoing(subject) {
                    visit(predicate, object)?;
                }
            }
            Self::Pack { pack, .. } => {
                if let Some(s) = pack.term_id(subject) {
                    Self::visit_union(pack, s, None, scope, |[_, p, o]| {
                        visit(
                            pack.term(p).expect("validated Pack term"),
                            pack.term(o).expect("validated Pack term"),
                        )
                    })?;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn visit_objects(
        &self,
        subject: &str,
        predicate: &str,
        scope: Option<&Execution<'_>>,
        mut visit: impl FnMut(&str) -> Result<()>,
    ) -> Result<()> {
        match self {
            Self::Memory(graph) => {
                for object in graph.object_terms(subject, predicate) {
                    visit(object)?;
                }
            }
            Self::Pack { pack, .. } => {
                if let (Some(s), Some(p)) = (pack.term_id(subject), pack.term_id(predicate)) {
                    Self::visit_union(pack, s, Some(p), scope, |[_, _, o]| {
                        visit(pack.term(o).expect("validated Pack term"))
                    })?;
                }
            }
        }
        Ok(())
    }

    fn visit_union(
        pack: &ontokiln_pack::v4::PackV4,
        subject: u32,
        predicate: Option<u32>,
        scope: Option<&Execution<'_>>,
        mut visit: impl FnMut([u32; 3]) -> Result<()>,
    ) -> Result<()> {
        let view = crate::shacl::targets::data_view();
        if let Some(scope) = scope {
            for triple in
                pack.checked_union_triples(Some(subject), predicate, None, view, || scope.check())
            {
                visit(triple?)?;
            }
        } else {
            for triple in pack.union_triples(Some(subject), predicate, None, view) {
                visit(triple)?;
            }
        }
        Ok(())
    }

    fn predicate_terms(
        &self,
        predicate: &str,
        object: Option<&str>,
        column: usize,
    ) -> BTreeSet<String> {
        match self {
            Self::Memory(graph) => graph
                .with_predicate(predicate)
                .filter(|t| object.is_none_or(|o| t[2] == o))
                .map(|t| t[column].clone())
                .collect(),
            Self::Pack { pack, .. } => {
                let Some(p) = pack.term_id(predicate) else {
                    return BTreeSet::new();
                };
                let o = match object {
                    Some(text) => {
                        let Some(id) = pack.term_id(text) else {
                            return BTreeSet::new();
                        };
                        Some(id)
                    }
                    None => None,
                };
                pack.union_triples(None, Some(p), o, crate::shacl::targets::data_view())
                    .map(|triple| {
                        pack.term(triple[column])
                            .expect("validated Pack term")
                            .to_owned()
                    })
                    .collect()
            }
        }
    }

    pub(crate) fn predicate_subjects(&self, predicate: &str) -> Result<BTreeSet<String>> {
        Ok(self.predicate_terms(predicate, None, 0))
    }
    pub(crate) fn predicate_objects(&self, predicate: &str) -> Result<BTreeSet<String>> {
        Ok(self.predicate_terms(predicate, None, 2))
    }
    pub(crate) fn instances_of(&self, class: &str) -> Result<BTreeSet<String>> {
        let mut pending = vec![class.to_owned()];
        let mut seen = HashSet::new();
        let mut instances = BTreeSet::new();
        let rdf_type = iri(&format!("{RDF}type"));
        let subclass = iri(&format!("{RDFS}subClassOf"));
        while let Some(class) = pending.pop() {
            if seen.insert(class.clone()) {
                instances.extend(self.predicate_terms(&rdf_type, Some(&class), 0));
                pending.extend(self.predicate_terms(&subclass, Some(&class), 0));
            }
        }
        Ok(instances)
    }
    pub(crate) fn check_error(&self) -> Result<()> {
        Ok(())
    }
}

struct QueryPlan {
    query: spargebra::Query,
    variables: BTreeSet<String>,
}

/// Query plans for one validation, using a Pack or a standalone RDF graph.
pub struct PreparedQueries<'a> {
    source: GraphSource<'a>,
    pack: Option<&'a ontokiln_pack::v4::PackV4>,
    scope: Option<&'a Execution<'a>>,
    dataset: RefCell<Option<oxrdf::Dataset>>,
    queries: RefCell<BTreeMap<String, QueryPlan>>,
}
impl<'a> PreparedQueries<'a> {
    fn new(source: GraphSource<'a>, pack: Option<&'a ontokiln_pack::v4::PackV4>) -> Self {
        Self {
            source,
            pack,
            scope: None,
            dataset: RefCell::new(None),
            queries: RefCell::new(BTreeMap::new()),
        }
    }

    pub(crate) fn with_scope(mut self, scope: Option<&'a Execution<'a>>) -> Self {
        self.scope = scope;
        self
    }
}

pub(crate) fn check_scope(scope: Option<&Execution<'_>>) -> Result<()> {
    if let Some(scope) = scope {
        scope.check()?;
    }
    Ok(())
}

impl PreparedQueries<'_> {
    pub(crate) fn check(&self) -> Result<()> {
        check_scope(self.scope)
    }

    pub(crate) fn scope(&self) -> Option<&Execution<'_>> {
        self.scope
    }

    pub fn select_focus(&self, text: &str, focus: &str) -> Result<Vec<BTreeMap<String, Term>>> {
        let plan = self.plan(text, true)?;
        ensure!(
            matches!(plan.query, spargebra::Query::Select { .. }),
            "profile requires a local SELECT query"
        );
        self.check()?;
        Ok(self
            .query_plan(plan, &BTreeMap::from([("this".into(), focus.into())]))?
            .1)
    }
    fn plan(&self, text: &str, select_only: bool) -> Result<std::cell::Ref<'_, QueryPlan>> {
        let mut plans = self.queries.borrow_mut();
        if !plans.contains_key(text) {
            let query = if select_only {
                crate::query::parse_local_select(text)?
            } else {
                crate::query::parse_local_query(text)?
            };
            let variables = crate::query::query_variables(&query);
            plans.insert(text.to_owned(), QueryPlan { query, variables });
        }
        drop(plans);
        Ok(std::cell::Ref::map(self.queries.borrow(), |plans| {
            &plans[text]
        }))
    }

    pub(crate) fn constraint_bindings(
        &self,
        text: &str,
        bindings: &BTreeMap<String, String>,
    ) -> Result<BoundQueryResult> {
        // The validation dataset exposes the union data graph only.
        ensure!(
            !self.plan(text, false)?.variables.contains("shapesGraph"),
            "SHACL shapesGraph binding is unavailable"
        );
        self.query_bindings(text, bindings)
    }

    // Inspect the actual SELECT projection before exposing hidden inputs.
    pub(crate) fn has_result_fields(&self, text: &str) -> Result<bool> {
        let plan = self.plan(text, false)?;
        let spargebra::Query::Select { pattern, .. } = &plan.query else {
            anyhow::bail!("SHACL constraint requires SELECT");
        };
        let mut found = false;
        pattern.on_in_scope_variable(|v| {
            found |= matches!(v.as_str(), "value" | "path" | "message" | "failure");
        });
        Ok(found)
    }

    pub fn query_bindings(
        &self,
        text: &str,
        bindings: &BTreeMap<String, String>,
    ) -> Result<BoundQueryResult> {
        self.check()?;
        self.query_plan(self.plan(text, false)?, bindings)
    }

    fn query_plan(
        &self,
        plan: std::cell::Ref<'_, QueryPlan>,
        bindings: &BTreeMap<String, String>,
    ) -> Result<BoundQueryResult> {
        use oxigraph::{model::Variable, sparql::SparqlEvaluator};
        // Only variable names are cached. Every focus supplies its own values.
        let bindings = bindings
            .iter()
            .filter(|(name, _)| plan.variables.contains(*name))
            .map(|(name, term)| (name.clone(), term.clone()))
            .collect::<BTreeMap<_, _>>();
        // Exposing bindings mutates the projection; never mutate the cached plan.
        let mut parsed = plan.query.clone();
        drop(plan);
        let was_ask = matches!(parsed, spargebra::Query::Ask { .. });
        if let spargebra::Query::Ask {
            dataset,
            pattern,
            base_iri,
        } = parsed
        {
            let pattern = match pattern {
                spargebra::algebra::GraphPattern::Project { inner, .. } => *inner,
                pattern => pattern,
            };
            parsed = spargebra::Query::Select {
                dataset,
                base_iri,
                pattern: spargebra::algebra::GraphPattern::Slice {
                    inner: Box::new(spargebra::algebra::GraphPattern::Project {
                        inner: Box::new(pattern),
                        variables: bindings
                            .keys()
                            .map(Variable::new)
                            .collect::<std::result::Result<Vec<_>, _>>()?,
                    }),
                    start: 0,
                    length: Some(1),
                },
            };
        }
        if let spargebra::Query::Select { pattern, .. } = &mut parsed {
            // SEP-0007 accepts substitutions only for projected variables.
            // Expose the SHACL prebindings internally. Report column selection
            // uses the original query plan, never this auxiliary projection.
            fn expose(
                pattern: &mut spargebra::algebra::GraphPattern,
                bindings: &BTreeMap<String, String>,
            ) -> Result<()> {
                use spargebra::algebra::GraphPattern;
                match pattern {
                    GraphPattern::Project { variables, .. } => {
                        for name in bindings.keys() {
                            let variable = Variable::new(name)?;
                            if !variables.contains(&variable) {
                                variables.push(variable);
                            }
                        }
                    }
                    GraphPattern::OrderBy { inner, .. }
                    | GraphPattern::Slice { inner, .. }
                    | GraphPattern::Distinct { inner }
                    | GraphPattern::Reduced { inner } => expose(inner, bindings)?,
                    _ => anyhow::bail!("SHACL SELECT projection is unavailable"),
                }
                Ok(())
            }
            expose(pattern, &bindings)?;
        }
        // SHACL prebindings can appear only in FILTER/BOUND expressions.
        // Optimizing before applying them would fold such variables as unbound.
        // Binding-safe quad joins remain available as a physical execution
        // choice without enabling those logical expression rewrites.
        let mut evaluator = SparqlEvaluator::new().without_optimizations();
        if let Some(scope) = self.scope {
            evaluator = evaluator.with_cancellation_token(scope.cancellation());
        }
        let mut query = evaluator.for_query(parsed);
        for (name, term) in &bindings {
            query = query.substitute_variable(Variable::new(name)?, term.parse::<Term>()?);
        }

        if let Some(pack) = self.pack {
            query.dataset_mut().set_available_named_graphs(Vec::new());
            if let Some(scope) = self.scope {
                let dataset = ontokiln_reasoner::v4::controlled_closure_dataset(pack, scope);
                let result = Self::collect_query_results(
                    query.on_queryable_dataset(dataset).execute()?,
                    was_ask,
                );
                self.check()?;
                return result;
            }
            return Self::collect_query_results(
                query
                    .on_queryable_dataset(ontokiln_reasoner::v4::closure_dataset(pack))
                    .execute()?,
                was_ask,
            );
        }
        let mut dataset = self.dataset.borrow_mut();
        if dataset.is_none() {
            *dataset = Some(self.source.get().query_dataset()?);
        }
        Self::collect_query_results(
            query
                .on_queryable_dataset(dataset.as_ref().expect("SHACL dataset"))
                .execute()?,
            was_ask,
        )
    }

    fn collect_query_results(
        result: oxigraph::sparql::QueryResults<'_>,
        was_ask: bool,
    ) -> Result<BoundQueryResult> {
        use oxigraph::sparql::QueryResults;
        if let QueryResults::Boolean(answer) = result {
            return Ok((Some(answer), vec![]));
        }
        let QueryResults::Solutions(result) = result else {
            anyhow::bail!("SHACL requires SELECT");
        };
        if was_ask {
            return Ok((
                Some(result.into_iter().next().transpose()?.is_some()),
                vec![],
            ));
        }
        let mut rows = vec![];
        let mut bytes = 0;
        for row in result {
            let row = row?;
            let row = row
                .iter()
                .map(|(variable, term)| (variable.as_str().to_owned(), term.clone()))
                .collect::<BTreeMap<_, _>>();
            bytes += row.values().map(|t| t.to_string().len()).sum::<usize>();
            ensure!(
                rows.len() < 4096 && bytes <= 1024 * 1024,
                ShaclBudgetExceeded("SHACL SELECT result budget exceeded")
            );
            rows.push(row);
        }
        Ok((None, rows))
    }
}

#[cfg(test)]
mod ordered_shape_tests {
    use super::*;

    #[test]
    fn focus_plan_preserves_each_binding_and_rejects_cached_ask() {
        let graph = Graph {
            triples: [
                ["<urn:a>", "<urn:step>", "<urn:m1>"],
                ["<urn:b>", "<urn:step>", "<urn:m2>"],
                ["<urn:m1>", "<urn:label>", "\"one\""],
                ["<urn:m2>", "<urn:label>", "\"two\""],
            ]
            .map(|row| row.map(str::to_owned))
            .into(),
        };
        let queries = graph.prepare_queries().unwrap();
        let select = "SELECT ?v WHERE { ?this <urn:step>/<urn:label> ?v }";
        for (focus, expected) in [("<urn:a>", "\"one\""), ("<urn:b>", "\"two\"")] {
            let values = queries.select_focus(select, focus).unwrap();
            assert_eq!(values.len(), 1);
            assert_eq!(values[0]["v"].to_string(), expected);
        }
        assert_eq!(queries.queries.borrow().len(), 1);

        let ask = "ASK { ?this <urn:step> ?mid }";
        let rejected = || {
            assert_eq!(
                queries
                    .select_focus(ask, "<urn:a>")
                    .unwrap_err()
                    .to_string(),
                "profile requires a local SELECT query"
            );
        };
        rejected();
        let (answer, _) = queries
            .query_bindings(ask, &BTreeMap::from([("this".into(), "<urn:a>".into())]))
            .unwrap();
        assert_eq!(answer, Some(true));
        rejected();
    }

    #[test]
    fn core_pack_reads_poll_while_skipping_duplicate_quads() {
        use ontokiln_pack::v4::{Metadata, PackV4, Statement};
        use ontokiln_reasoner::v4::controlled::{Options, Status};

        let mut terms: Vec<_> = (0..600).map(|id| format!("<urn:g{id:03}>")).collect();
        terms.extend(["<urn:o>", "<urn:p>", "<urn:s>"].map(str::to_owned));
        let rows = (0..600)
            .map(|graph| Statement {
                quad: [graph, 602, 601, 600],
                asserted: true,
                sources: vec![],
            })
            .collect();
        let pack =
            PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true)).unwrap();
        let graph = Graph::default();
        let data = ValidationData::Pack {
            pack: &pack,
            graph: GraphSource::Ready(&graph),
        };
        for outgoing in [false, true] {
            let options = Options {
                max_scan_rows: Some(0),
                ..Options::default()
            };
            let mut seen = 0;
            let response = Execution::run(&options, |scope| {
                let receive = |object: &str| {
                    assert_eq!(object, "<urn:o>");
                    seen += 1;
                    options.cancellation.cancel();
                    Ok(())
                };
                let result = if outgoing {
                    let mut receive = receive;
                    data.visit_outgoing("<urn:s>", Some(scope), |predicate, object| {
                        assert_eq!(predicate, "<urn:p>");
                        receive(object)
                    })
                } else {
                    data.visit_objects("<urn:s>", "<urn:p>", Some(scope), receive)
                };
                // The visitor must see an error before the request's final check.
                assert!(result.is_err());
                result?;
                Ok(vec![])
            });
            assert_eq!(seen, 1);
            assert_eq!(response.report.status, Status::Cancelled);
            assert_eq!(response.report.scan_rows, 0);
            assert!(response.answer.is_none());
        }
    }

    #[test]
    fn borrowed_shape_index_agrees_with_canonical_ranges() {
        let shapes = Graph {
            triples: [
                ["a", "a", "z"],
                ["a", "aa", "a"],
                ["aa", "a", "b"],
                ["aa", "a", "a"],
                ["aa", "a", "c"],
                ["b", "a", "z"],
            ]
            .map(|row| row.map(String::from))
            .into_iter()
            .collect(),
        };
        for index in [shapes.indexed(), shapes.indexed().with_spo()] {
            for subject in ["", "a", "aa", "ab", "b", "c"] {
                for predicate in ["", "a", "aa", "b"] {
                    let expected: Vec<_> = shapes.object_terms(subject, predicate).collect();
                    let actual: Vec<_> = index.object_terms(subject, predicate).collect();
                    assert_eq!(actual, expected);
                    assert_eq!(
                        index.objects(subject, predicate),
                        shapes.objects(subject, predicate)
                    );
                }
            }
        }
    }
}
