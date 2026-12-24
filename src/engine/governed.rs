//! Opt-in compiled requests with a shared workspace pool. Unsupported
//! SPARQL never falls back to an ungoverned evaluator.
use super::OntologyEngine;
use anyhow::{Context, Result, bail, ensure};
use ontokiln_compiler::v4_materialize::Rule;
pub use ontokiln_compiler::v4_materialize::governed::{
    Access, Answer, Choice, Distinct, Envelope, Forecast, Governor, Limits, Output, Plan, Prepared,
    ReadOptions, Reduction, Rejected, Step, Stop, Usage,
};
use ontokiln_pack::v4::{DEFAULT_GRAPH, View};
use oxigraph::sparql::results::{QueryResultsFormat, QueryResultsSerializer};
use oxrdf::{Term, Variable};
use serde_json::json;
use spargebra::{
    Query,
    algebra::{AggregateExpression, AggregateFunction, Expression, GraphPattern as G},
    term::TermPattern,
};
use std::io::Write;

pub fn rules<'a>(engine: &'a OntologyEngine, view: View, program: &[Rule]) -> Result<Prepared<'a>> {
    Prepared::rules(engine.pack(), view, program)
}

fn pattern(g: &G, graph: Option<&str>, rows: &mut Vec<Vec<String>>) -> Result<()> {
    match g {
        G::Bgp { patterns } => {
            ensure!(!patterns.is_empty(), "empty BGP outside governed profile");
            for p in patterns {
                ensure!(rows.len() < 16, "governed body exceeds 16 atoms");
                let term = |t: &TermPattern| {
                    matches!(
                        t,
                        TermPattern::NamedNode(_)
                            | TermPattern::Variable(_)
                            | TermPattern::Literal(_)
                    )
                };
                ensure!(
                    term(&p.subject) && term(&p.object),
                    "unsupported pattern term"
                );
                rows.push(vec![
                    graph.unwrap_or("DEFAULT").to_owned(),
                    p.subject.to_string(),
                    p.predicate.to_string(),
                    p.object.to_string(),
                ]);
            }
        }
        G::Join { left, right } => {
            pattern(left, graph, rows)?;
            pattern(right, graph, rows)?;
        }
        G::Graph { name, inner } if graph.is_none() => {
            pattern(inner, Some(&name.to_string()), rows)?
        }
        _ => bail!("unsupported governed algebra: expected a conjunction of triple patterns"),
    }
    Ok(())
}

/// Compile local SELECT/ASK on the chosen view. No evaluation takes place.
pub fn query<'a>(engine: &'a OntologyEngine, text: &str, view: View) -> Result<Prepared<'a>> {
    crate::query::local_query(text)?;
    let parsed = spargebra::SparqlParser::new().parse_query(text)?;
    let (mut body, ask) = match &parsed {
        Query::Select { pattern, .. } => (pattern, false),
        Query::Ask { pattern, .. } => (pattern, true),
        _ => bail!("expected SELECT or ASK"),
    };
    let mut skip = 0;
    let mut limit = u64::MAX;
    if let G::Slice {
        inner,
        start,
        length,
    } = body
    {
        skip = *start as u64;
        limit = length.map_or(u64::MAX, |n| n as u64);
        body = inner;
    }
    let mut options = ReadOptions::default();
    if let G::Distinct { inner } = body {
        ensure!(!ask, "unexpected ASK projection");
        options.distinct = Some(Distinct::Projection);
        body = inner;
    }
    let output = if ask {
        if let G::Project { inner, .. } = body {
            body = inner;
        }
        Output::Ask
    } else if let G::Project { inner, variables } = body {
        body = inner;
        if let G::Extend {
            inner,
            variable,
            expression: Expression::Variable(source),
        } = body
            && let G::Group {
                inner,
                variables: keys,
                aggregates,
            } = inner.as_ref()
            && let [(alias, aggregate)] = aggregates.as_slice()
            && keys.is_empty()
            && alias == source
            && variables.as_slice() == [variable.clone()]
        {
            ensure!(
                skip == 0 && limit == u64::MAX,
                "sliced aggregation outside governed profile"
            );
            // Outer DISTINCT of a single aggregate row is redundant.
            options.distinct = match aggregate {
                AggregateExpression::CountSolutions { distinct: false } => None,
                AggregateExpression::FunctionCall {
                    name: AggregateFunction::Count,
                    expr: Expression::Variable(v),
                    distinct: true,
                } => Some(Distinct::Count(v.as_str().to_owned())),
                _ => bail!("expected COUNT(*) or COUNT(DISTINCT ?variable)"),
            };
            body = inner;
            Output::Count(variable.as_str().to_owned())
        } else {
            ensure!(
                !variables.is_empty(),
                "empty projection outside governed profile"
            );
            Output::Select(variables.iter().map(|v| v.as_str().to_owned()).collect())
        }
    } else {
        bail!("unsupported governed projection")
    };
    // Only the left spine may contain OPTIONAL. Flattening a right-nested
    // left join or moving a group across a FILTER would change its meaning.
    let mut optional = vec![];
    while let G::LeftJoin {
        left,
        right,
        expression: None,
    } = body
    {
        ensure!(optional.len() < 15, "governed body exceeds 16 atoms");
        optional.push(right);
        body = left;
    }
    let mut atoms = vec![];
    pattern(body, None, &mut atoms)?;
    for right in optional.into_iter().rev() {
        options.optional_starts.push(atoms.len());
        pattern(right, None, &mut atoms)?;
    }
    Prepared::read_with(engine.pack(), view, atoms, output, skip, limit, options)
}

/// Serialize only after successful execution. JSON output and term decoding
/// are caller-side costs. There is no second in-memory result table.
pub fn write_answer(answer: &Answer<'_, '_>, mut out: impl Write) -> Result<()> {
    let task = answer.prepared();
    let term = |id| task.term(id).context("invalid result ID");
    match task.output() {
        Output::Ask => serde_json::to_writer(out, &json!({"head":{},"boolean":answer.count()>0}))?,
        Output::Count(name) => serde_json::to_writer(
            out,
            &json!({"head":{"vars":[name]},
            "results":{"bindings":[{(name):{"type":"literal","datatype":"http://www.w3.org/2001/XMLSchema#integer","value":answer.count().to_string()}}]}}),
        )?,
        Output::Select(names) => {
            // Use the same SPARQL Results codec as the classic reader.
            // Reuse a single decoded row, including RDF 1.2 triple terms.
            let vars = names
                .iter()
                .map(Variable::new)
                .collect::<Result<Vec<_>, _>>()?;
            let mut writer = QueryResultsSerializer::from_format(QueryResultsFormat::Json)
                .serialize_solutions_to_writer(out, vars.clone())?;
            let mut fields = Vec::with_capacity(vars.len());
            for row in answer.rows() {
                fields.clear();
                for (var, &id) in vars.iter().zip(row) {
                    if id != u32::MAX {
                        fields.push((var, term(id)?.parse::<Term>()?));
                    }
                }
                writer.serialize(fields.iter().map(|(v, t)| (*v, t)))?;
            }
            writer.finish()?;
        }
        Output::Inferred => {
            out.write_all(b"[")?;
            for (i, [g, s, p, o]) in answer.facts().enumerate() {
                if i != 0 {
                    out.write_all(b",")?;
                }
                let graph = if g == DEFAULT_GRAPH {
                    None
                } else {
                    Some(term(g)?)
                };
                serde_json::to_writer(&mut out, &(graph, term(s)?, term(p)?, term(o)?))?;
            }
            out.write_all(b"]")?;
        }
    }
    Ok(())
}
