//! Bind the replay profile to the ordinary Rust compiler and physical graphs.
use super::Context;
use anyhow::{Result, ensure};
use ontokiln::engine::OntologyEngine;
use ontokiln_compiler::{Rule, Source};
use ontokiln_pack::v4::Document;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path};

const PROFILE: &str = "datalog-v1";

fn transitive(context: &Context) -> Rule {
    let graph = context
        .graph
        .as_ref()
        .map_or_else(|| "DEFAULT".to_owned(), |g| format!("<{g}>"));
    let atom = |s: &str, o: &str| {
        vec![
            graph.clone(),
            s.to_owned(),
            format!("<{}>", context.predicate),
            o.to_owned(),
        ]
    };
    Rule {
        rule_id: "transitive".into(),
        head: atom("?x", "?z"),
        body: vec![atom("?x", "?y"), atom("?y", "?z")],
        filters: vec![],
    }
}

// The caller admits only the simple URNs of the demo profile. Document
// identifiers never become paths and never determine the RDF graph.
fn documents(context: &Context) -> (Vec<Document>, Vec<String>) {
    let mut by_id = BTreeMap::<&str, Vec<String>>::new();
    for (id, (g, s, p, o)) in &context.sources {
        let graph = g
            .as_ref()
            .map_or_else(String::new, |iri| format!(" <{iri}>"));
        by_id
            .entry(id)
            .or_default()
            .push(format!("<{s}> <{p}> <{o}>{graph} .\n"));
    }
    by_id
        .into_iter()
        .map(|(id, mut lines)| {
            lines.sort_unstable();
            let text = lines.concat();
            let document = Document {
                document_id: id.to_owned(),
                sha256: format!("{:x}", Sha256::digest(text.as_bytes())),
                format: "nquads".into(),
                base_iri: None,
            };
            (document, text)
        })
        .unzip()
}

pub(super) fn open(context: &Context, load: Option<&Path>) -> Result<OntologyEngine> {
    ensure!(
        context.profile == "transitive-iri-v1",
        "unsupported replay profile"
    );
    let rules = [transitive(context)];
    let (docs, texts) = documents(context);
    let engine = if let Some(path) = load {
        OntologyEngine::load_pack(path)?
    } else {
        let dir = tempfile::tempdir()?;
        let mut sources = Vec::new();
        for (i, (document, text)) in docs.iter().zip(texts).enumerate() {
            let path = dir.path().join(format!("{i}.nq"));
            fs::write(&path, text)?;
            sources.push(Source {
                path,
                document_id: document.document_id.clone(),
                format: document.format.clone(),
                expected_sha256: document.sha256.clone(),
                base_iri: None,
            });
        }
        OntologyEngine::build(&sources, PROFILE, &rules)?.0
    };

    // Match the compiler's recipe for already-normalized four-cell atoms.
    // This guards against accidental snapshot mixups. The Pack is still a
    // trusted producer artifact, and Lean checks leaves against the context.
    let meta = engine.pack().metadata();
    ensure!(
        meta.profile_id == PROFILE && meta.fixpoint_reached,
        "expected a complete datalog-v1 Pack"
    );
    let tree = format!("{:x}", Sha256::digest(serde_json::to_vec(&docs)?));
    ensure!(
        meta.documents == docs && meta.source_tree_digest == tree,
        "Pack sources differ from replay context"
    );
    let recipe = serde_json::to_vec(&(PROFILE, &rules))?;
    let fingerprint = Sha256::new()
        .chain_update(tree)
        .chain_update(recipe)
        .finalize();
    ensure!(
        meta.semantic_fingerprint == format!("{fingerprint:x}"),
        "Pack rules differ from replay context"
    );
    Ok(engine)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reload_matches_document_contents_and_rule_even_if_order_changes() -> Result<()> {
        let mut ctx = Context {
            profile: "transitive-iri-v1".into(),
            graph: None,
            predicate: "urn:p".into(),
            sources: vec![
                (
                    "D2".into(),
                    (None, "urn:b".into(), "urn:p".into(), "urn:c".into()),
                ),
                (
                    "D1".into(),
                    (None, "urn:a".into(), "urn:p".into(), "urn:b".into()),
                ),
                (
                    "D1".into(),
                    (None, "urn:b".into(), "urn:p".into(), "urn:c".into()),
                ),
            ],
        };
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("snapshot.pack");
        open(&ctx, None)?.save_pack(&path)?;
        ctx.sources.reverse();
        let engine = open(&ctx, Some(&path))?;
        assert_eq!(engine.pack().quad_count(), 3);
        ctx.graph = Some("urn:other".into());
        assert!(open(&ctx, Some(&path)).is_err());
        ctx.graph = None;
        ctx.sources.pop(); // Same facts, but one source of b→c has gone away.
        assert!(open(&ctx, Some(&path)).is_err());
        Ok(())
    }
}
