//! Experimental SELECT/ASK execution with request budgets and optional analysis.
use super::{BoundRequest, InitialTerms, OntologyEngine};
use crate::query::request::{self, Execution};
use anyhow::Result;
use ontokiln_pack::v4::View;
use ontokiln_reasoner::parameters::{Parameter, ValuesTable};
use ontokiln_reasoner::v4::controlled::Execution as Scope;
pub use ontokiln_reasoner::v4::controlled::{CancellationToken, Options, Report, Response, Status};
use spargebra::Query;
use std::collections::BTreeMap;

pub fn query(engine: &OntologyEngine, text: &str, view: View, options: &Options) -> Response {
    // The plain entry point treats all IRIs as data, including IRIs that
    // would be reserved parameter slots in query_bound.
    Scope::run(options, |scope| {
        crate::query::local_query(text)?;
        let parsed = spargebra::SparqlParser::new().parse_query(text)?;
        scope.evaluate(&engine.reasoner, &parsed, view, &[])
    })
}

pub fn query_bound(
    engine: &OntologyEngine,
    text: &str,
    view: View,
    parameters: &BTreeMap<String, Parameter>,
    rdf_bindings: &BTreeMap<String, String>,
    values: &[ValuesTable],
    options: &Options,
) -> Response {
    let request = BoundRequest {
        engine: &engine.reasoner,
        query: text,
        view,
        parameters,
        rdf_bindings,
        values,
        overlay: &[],
    };
    Scope::run(options, |scope| {
        request::run(&Controlled { request, scope })
    })
}

struct Controlled<'a> {
    request: BoundRequest<'a>,
    scope: &'a Scope<'a>,
}

// Delegate admission, binding and projection to the same adapter as query_bound.
impl Execution<Query, InitialTerms, Vec<String>, Vec<u8>, anyhow::Error> for Controlled<'_> {
    fn prepare(&self) -> Result<Query> {
        self.request.prepare()
    }
    fn has_bindings(&self) -> bool {
        self.request.has_bindings()
    }
    fn select(query: &Query) -> bool {
        BoundRequest::select(query)
    }
    fn expose(&self, query: Query) -> Result<(Query, Option<Vec<String>>)> {
        self.request.expose(query)
    }
    fn terms(&self) -> Result<InitialTerms> {
        self.request.terms()
    }
    fn execute(&self, query: Query, bindings: InitialTerms) -> Result<Vec<u8>> {
        self.scope
            .evaluate(self.request.engine, &query, self.request.view, &bindings)
    }
    fn restrict(bytes: Vec<u8>, columns: Vec<String>) -> Result<Vec<u8>> {
        BoundRequest::restrict(bytes, columns)
    }
}
