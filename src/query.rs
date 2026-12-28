//! Read-only SPARQL helpers shared by Full and standard SHACL constraints.
pub(crate) mod request;
use anyhow::{Context, Result, ensure};
use oxigraph::model::Term;
use oxigraph::sparql::QueryResults;
use serde_json::{Map, Value, json};

/// Expose fixed input variables to SEP-0007 without changing public SELECT columns or ASK results.
pub fn expose_bindings(
    query: &mut spargebra::Query,
    names: impl Iterator<Item = String>,
) -> Result<Option<Vec<String>>> {
    use spargebra::algebra::GraphPattern;
    fn projection(pattern: &mut GraphPattern) -> Result<&mut Vec<oxrdf::Variable>> {
        match pattern {
            GraphPattern::Project { variables, .. } => Ok(variables),
            GraphPattern::OrderBy { inner, .. }
            | GraphPattern::Slice { inner, .. }
            | GraphPattern::Distinct { inner }
            | GraphPattern::Reduced { inner } => projection(inner),
            _ => anyhow::bail!("SELECT projection is unavailable"),
        }
    }
    let (pattern, is_select) = match query {
        spargebra::Query::Select { pattern, .. } => (pattern, true),
        spargebra::Query::Ask { pattern, .. } => (pattern, false),
        _ => return Ok(None),
    };
    let variables = projection(pattern)?;
    let original = is_select.then(|| variables.iter().map(|v| v.as_str().to_owned()).collect());
    const INDEX_THRESHOLD: usize = 64;
    let many_names = names.size_hint().0 >= INDEX_THRESHOLD;
    let mut index = None;
    for name in names {
        let variable = oxrdf::Variable::new(name)?;
        if many_names && index.is_none() && variables.len() >= INDEX_THRESHOLD {
            index = Some(
                variables
                    .iter()
                    .cloned()
                    .collect::<std::collections::HashSet<_>>(),
            );
        }
        let added = match &mut index {
            Some(index) => index.insert(variable.clone()),
            None => !variables.contains(&variable),
        };
        if added {
            variables.push(variable);
        }
    }
    Ok(original)
}

#[derive(Clone)]
struct Token<'a> {
    word: &'a str,
    start: usize,
    end: usize,
}

fn tokens(text: &str) -> Vec<Token<'_>> {
    let b = text.as_bytes();
    let mut i = 0;
    let mut result = vec![];
    while i < b.len() {
        // PN_LOCAL_ESC in a prefixed name is data, even for #, ?, $ and '.
        if b[i] == b'\\' && b.get(i + 1).is_some_and(u8::is_ascii_punctuation) {
            i += 2;
            continue;
        }
        if b[i] == b'#' {
            while i < b.len() && !request::comment_end(b[i]) {
                i += 1;
            }
            continue;
        }
        if b[i] == b'\'' || b[i] == b'"' {
            let q = b[i];
            let n = if i + 2 < b.len() && b[i + 1] == q && b[i + 2] == q {
                3
            } else {
                1
            };
            i += n;
            while i < b.len() {
                if b[i] == b'\\' {
                    i = (i + 2).min(b.len());
                } else if b[i..].starts_with(&[q; 3][..n]) {
                    i += n;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if b[i] == b'<'
            && let Some(n) = request::iri_end(&b[i + 1..])
        {
            i += n + 2;
            continue;
        }
        let start = i;
        if b[i] == b'?' || b[i] == b'$' || b[i].is_ascii_alphabetic() || b[i] == b'_' {
            i += 1;
            while i < b.len() {
                if b[i].is_ascii_alphanumeric() || b[i] == b'_' {
                    i += 1;
                } else if b[i] >= 128 {
                    i += text[i..]
                        .chars()
                        .next()
                        .expect("UTF-8 character")
                        .len_utf8();
                } else {
                    break;
                }
            }
        } else if b"{}()".contains(&b[i]) {
            i += 1;
        } else {
            i += 1;
            continue;
        }
        result.push(Token {
            word: &text[start..i],
            start,
            end: i,
        });
    }
    result
}

impl request::Lexeme<str> for Token<'_> {
    fn keyword(&self) -> bool {
        self.word.eq_ignore_ascii_case("FROM") || self.word.eq_ignore_ascii_case("SERVICE")
    }
    fn qualified(&self, source: &str) -> bool {
        source.as_bytes().get(self.start.wrapping_sub(1)) == Some(&b':')
    }
}

impl request::Row<std::collections::BTreeSet<&oxrdf::Variable>, anyhow::Error>
    for Option<oxrdf::Variable>
{
    fn restrict(&mut self, keep: &std::collections::BTreeSet<&oxrdf::Variable>) -> Result<()> {
        if self
            .as_ref()
            .is_some_and(|variable| !keep.contains(variable))
        {
            *self = None;
        }
        Ok(())
    }
}

fn local(text: &str, mode: request::Mode, message: &str) -> Result<spargebra::Query> {
    let parsed = spargebra::SparqlParser::new().parse_query(text)?;
    // A spelling like service:label or ex:derived-from can contain a
    // keyword. Resolve ambiguous tokens with the parser, which expands
    // prefixed names and keeps operators (including SERVICE:remote).
    // Never execute the rendered text or render ordinary local queries.
    if !request::local_tokens(text, &tokens(text)) {
        let expanded = parsed.to_string();
        ensure!(
            request::local_tokens(expanded.as_str(), &tokens(&expanded)),
            "external query I/O is disabled"
        );
    }
    let kind = match parsed {
        spargebra::Query::Select { .. } => request::Kind::Select,
        spargebra::Query::Construct { .. } => request::Kind::Construct,
        spargebra::Query::Ask { .. } => request::Kind::Ask,
        spargebra::Query::Describe { .. } => request::Kind::Describe,
    };
    ensure!(
        request::accepted(mode, kind, parsed.dataset().is_some()),
        "{message}"
    );
    Ok(parsed)
}

pub fn local_query(text: &str) -> Result<()> {
    parse_local_query(text).map(drop)
}

pub(crate) fn parse_local_query(text: &str) -> Result<spargebra::Query> {
    local(
        text,
        request::Mode::Public,
        "only local SELECT/ASK queries are supported",
    )
}

fn variable_names(text: &str) -> std::collections::BTreeSet<String> {
    tokens(text)
        .into_iter()
        .filter_map(|token| {
            token
                .word
                .strip_prefix(['?', '$'])
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
        })
        .collect()
}

// In 1<2&&$x>0 the substring <2&&$x> also looks like a relative IRI.
// Use the parser's unambiguous spelling for discovery only. The evaluator
// always receives the original algebra, never a reparsed rendering.
pub(crate) fn query_variables(query: &spargebra::Query) -> std::collections::BTreeSet<String> {
    variable_names(&query.to_string())
}

pub fn contains_variable(text: &str, name: &str) -> bool {
    match spargebra::SparqlParser::new().parse_query(text) {
        Ok(query) => query_variables(&query),
        Err(_) => variable_names(text), // Also support query fragments.
    }
    .contains(name)
}

pub fn local_select(text: &str) -> Result<()> {
    parse_local_select(text).map(drop)
}

pub(crate) fn parse_local_select(text: &str) -> Result<spargebra::Query> {
    local(
        text,
        request::Mode::SelectOnly,
        "profile requires a local SELECT query",
    )
}

pub fn local_derived_query(text: &str) -> Result<()> {
    parse_local_derived_query(text).map(drop)
}

pub(crate) fn parse_local_derived_query(text: &str) -> Result<spargebra::Query> {
    local(
        text,
        request::Mode::Derived,
        "derived data requires a local SELECT s p o or CONSTRUCT query",
    )
}

pub fn shacl_path(text: &str, path: Option<&str>) -> Result<String> {
    let mut matches = tokens(text)
        .into_iter()
        .filter(|t| t.word == "$PATH" || t.word == "?PATH");
    let Some(first) = matches.next() else {
        return Ok(text.to_owned());
    };
    let path = path.context("SHACL PATH requires a PropertyShape path")?;
    let mut output = String::with_capacity(text.len());
    let mut copied = 0;
    for token in std::iter::once(first).chain(matches) {
        output.push_str(&text[copied..token.start]);
        output.push_str(path);
        copied = token.end;
    }
    output.push_str(&text[copied..]);
    Ok(output)
}

pub fn term_json(term: &Term) -> Value {
    match term {
        Term::NamedNode(n) => json!({"type":"uri","value":n.as_str()}),
        Term::BlankNode(n) => json!({"type":"bnode","value":n.as_str()}),
        Term::Literal(l) => {
            let mut item = json!({"type":"literal","value":l.value()});
            if let Some(lang) = l.language() {
                item["xml:lang"] = json!(lang);
            } else {
                item["datatype"] = json!(l.datatype().as_str());
            }
            item
        }
        #[allow(unreachable_patterns)]
        _ => json!({"type":"unsupported","value":term.to_string()}),
    }
}

pub fn rdf_triple(row: &Value) -> Result<[String; 3]> {
    use oxigraph::model::{BlankNode, Literal, NamedNode};
    let term = |cell: &Value| -> Result<Term> {
        let value = cell["value"].as_str().context("derived RDF term value")?;
        Ok(match cell["type"].as_str() {
            Some("uri") => NamedNode::new(value)?.into(),
            Some("bnode") => BlankNode::new(value)?.into(),
            Some("literal") => match (cell["xml:lang"].as_str(), cell["datatype"].as_str()) {
                (Some(lang), _) => Literal::new_language_tagged_literal(value, lang)?.into(),
                (_, Some(datatype)) => {
                    Literal::new_typed_literal(value, NamedNode::new(datatype)?).into()
                }
                _ => Literal::new_simple_literal(value).into(),
            },
            _ => anyhow::bail!(
                "INVALID_QUERY|derived query returned an unbound or unsupported RDF term"
            ),
        })
    };
    let s = term(&row["s"])?;
    let p = term(&row["p"])?;
    let o = term(&row["o"])?;
    ensure!(
        matches!(s, Term::NamedNode(_) | Term::BlankNode(_)) && matches!(p, Term::NamedNode(_)),
        "INVALID_QUERY|derived query returned an invalid RDF subject or predicate"
    );
    Ok([s.to_string(), p.to_string(), o.to_string()])
}

pub fn collect(
    results: QueryResults<'_>,
    max_rows: usize,
    max_bytes: usize,
    view: &str,
) -> Result<Value> {
    match results {
        QueryResults::Boolean(value) => Ok(
            json!({"boolean":value,"variables":[],"items":[],"complete":true,"truncated":false,"query_type":"ASK","view":view}),
        ),
        QueryResults::Solutions(rows) => {
            let vars = rows
                .variables()
                .iter()
                .map(|v| v.as_str().to_owned())
                .collect::<Vec<_>>();
            let mut items = Vec::new();
            let mut bytes = 0;
            for row in rows {
                ensure!(items.len() < max_rows, "query output row budget exceeded");
                let row = row?;
                let mut item = Map::new();
                for (var, term) in row.iter() {
                    item.insert(var.as_str().into(), term_json(term));
                }
                bytes += serde_json::to_vec(&item)?.len();
                ensure!(bytes <= max_bytes, "query output byte budget exceeded");
                items.push(Value::Object(item));
            }
            Ok(
                json!({"variables":vars,"items":items,"complete":true,"truncated":false,"query_type":"SELECT","view":view}),
            )
        }
        QueryResults::Graph(triples) => {
            let mut items = Vec::new();
            let mut bytes = 0;
            let mut seen = std::collections::HashSet::new();
            for triple in triples {
                let triple = triple?;
                if !seen.insert(triple.clone()) {
                    continue;
                }
                ensure!(items.len() < max_rows, "query output row budget exceeded");
                let row = json!({"s":term_json(&triple.subject.into()),
                    "p":term_json(&triple.predicate.into()),"o":term_json(&triple.object)});
                bytes += serde_json::to_vec(&row)?.len();
                ensure!(bytes <= max_bytes, "query output byte budget exceeded");
                items.push(row);
            }
            Ok(
                json!({"variables":["s","p","o"],"items":items,"complete":true,"truncated":false,"query_type":"CONSTRUCT","view":view}),
            )
        }
    }
}
