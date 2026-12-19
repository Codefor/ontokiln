//! Optional SHACL diagnostics for a frozen set of documents. Source documents
//! describe where an RDF statement occurs, not why a rule inferred a fact.
use super::{OntologyEngine, read_shape_sources};
use crate::rdf_graph::iri;
use anyhow::{Context, Result};
use ontokiln_compiler::v4::Source;
use ontokiln_pack::v4::{DEFAULT_GRAPH, Document, PackV4, View};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Definitions = BTreeMap<String, BTreeSet<usize>>;
type Catalog = BTreeMap<String, Document>;

/// Validate external sources (or embedded Shapes with None) and annotate
/// already aggregated violations. Every document reference is report-local.
/// Exact matches use RDF terms, never display strings, union membership guesses
/// or the names of input files as graph IRIs.
pub fn validate(
    engine: &OntologyEngine,
    sources: Option<&[Source]>,
    selected_shapes: Option<&BTreeSet<String>>,
    focus_node: Option<&str>,
    max_depth: usize,
) -> Result<Value> {
    let mut definitions = Definitions::new();
    let shapes = sources
        .map(|docs| {
            read_shape_sources(docs, |index, subject| {
                definitions
                    .entry(subject.to_owned())
                    .or_default()
                    .insert(index);
            })
        })
        .transpose()?;
    let mut outcome = engine.validate(shapes.as_ref(), selected_shapes, focus_node, max_depth)?;
    let pack = engine.pack();
    let mut catalog = BTreeMap::new();
    let rows = outcome["report"]["violations"]
        .as_array_mut()
        .context("missing SHACL violations")?;
    for row in rows {
        let mut definitions_for = |name: &str| {
            definition_documents(
                pack,
                sources,
                &mut definitions,
                &mut catalog,
                row[name].as_str(),
            )
        };
        let shape = definitions_for("source_shape");
        let constraint = definitions_for("source_constraint");
        // A closed property shape can report an outgoing edge of the *value*.
        let subject = row["subject_term"]
            .as_str()
            .or_else(|| row["focus_term"].as_str());
        let object = row["value_term"].as_str();
        let mut evidence = json!({
            "shape_documents": shape,
            "constraint_documents": constraint,
            "data": matches(pack, subject, row["path"].as_str(), object, &mut catalog),
        });
        if let Some(property) = row["compared_property"].as_str() {
            // equals and disjoint use the same RDF term on both sides.
            let other = row["compared_term"].as_str().or(object);
            evidence["comparison"] = matches(pack, subject, Some(property), other, &mut catalog);
        }
        row["provenance"] = evidence;
    }
    outcome["report"]["provenance"] = json!({
        "documents": catalog,
        "source_tree_digest": pack.metadata().source_tree_digest,
        "semantic_fingerprint": pack.metadata().semantic_fingerprint,
        "embedded_shapes": sources.is_none(),
    });
    Ok(outcome)
}

// A shape can be defined across files. Cache by scoped subject, never by
// the original local blank label or a source path.
fn definition_documents(
    pack: &PackV4,
    sources: Option<&[Source]>,
    definitions: &mut Definitions,
    catalog: &mut Catalog,
    name: Option<&str>,
) -> Vec<String> {
    let Some(name) = name else { return Vec::new() };
    let term = if name.starts_with("_:") {
        name.to_owned()
    } else {
        iri(name)
    };
    let indices = definitions.entry(term.clone()).or_insert_with(|| {
        let mut found = BTreeSet::new();
        if sources.is_none()
            && let Some(id) = pack.term_id(&term)
        {
            for (index, _) in pack.matching(Some(id), None, None, None, View::Asserted) {
                found.extend(
                    pack.sources(index)
                        .expect("validated row")
                        .iter()
                        .map(|&n| n as usize),
                );
            }
        }
        found
    });
    indices
        .iter()
        .map(|&index| match sources {
            Some(docs) => {
                let key = format!("shapes:{index}");
                catalog.entry(key.clone()).or_insert_with(|| {
                    let source = &docs[index];
                    Document {
                        document_id: source.document_id.clone(),
                        sha256: source.expected_sha256.clone(),
                        format: source.format.clone(),
                        base_iri: source.base_iri.clone(),
                    }
                });
                key
            }
            None => reference(pack, index, catalog),
        })
        .collect()
}

fn reference(pack: &PackV4, index: usize, catalog: &mut Catalog) -> String {
    let key = format!("pack:{index}");
    catalog
        .entry(key.clone())
        .or_insert_with(|| pack.metadata().documents[index].clone());
    key
}

fn matches(
    pack: &PackV4,
    subject: Option<&str>,
    predicate: Option<&str>,
    object: Option<&str>,
    catalog: &mut Catalog,
) -> Value {
    let Some(object) = object else {
        return json!({"status":"no_value", "quads":[]});
    };
    let Some(predicate) = predicate.filter(|p| p.starts_with('<')) else {
        return json!({"status":"no_direct_path", "quads":[]});
    };
    let mut quads = Vec::new();
    // None in matching() means wildcard. Never submit a missing term as None.
    if let (Some(s), Some(p), Some(o)) = (
        subject.and_then(|term| pack.term_id(term)),
        pack.term_id(predicate),
        pack.term_id(object),
    ) {
        for (index, [graph, _, _, _]) in
            pack.matching(Some(s), Some(p), Some(o), None, View::Closure)
        {
            let graph_term =
                (graph != DEFAULT_GRAPH).then(|| pack.term(graph).expect("validated graph"));
            let documents = pack
                .sources(index)
                .expect("validated row")
                .iter()
                .map(|&n| reference(pack, n as usize, catalog))
                .collect::<Vec<_>>();
            quads.push(json!({
                "graph_term": graph_term,
                "asserted": pack.is_asserted(index),
                "documents": documents,
            }));
        }
    }
    json!({"status": if quads.is_empty() { "no_match" } else { "matched" }, "quads":quads})
}
