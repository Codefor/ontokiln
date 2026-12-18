//! Bind the replay profile to the ordinary Rust compiler and physical graphs.
use super::Context;
use anyhow::{Result, ensure};
use ontokiln::engine::OntologyEngine;
use ontokiln_compiler::{Rule, Source};
use ontokiln_pack::v4::Document;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path};

struct Recipe {
    profile: &'static str,
    builtin_count: usize,
    rules: Vec<Rule>,
}

// The compiler inserts built-ins before user rules and fingerprints
// normalized four-cell rows. Keep the very same order for Pack admission
// and for interpreting premise references in a certificate.
fn recipe(ctx: &Context) -> Result<Recipe> {
    let profile = if ctx.profile == "rdfs-supported-v1" {
        "rdfs-supported-v1"
    } else {
        "datalog-v1"
    };
    let mut rules = ontokiln_compiler::v4_materialize::profile_rules(profile)?;
    for rule in &mut rules {
        for row in std::iter::once(&mut rule.head).chain(&mut rule.body) {
            ensure!(row.len() == 3, "unexpected built-in graph");
            row.insert(0, "DEFAULT".into());
        }
    }
    let builtin_count = rules.len();
    let graph = ctx
        .graph
        .as_ref()
        .map_or_else(|| "DEFAULT".to_owned(), |g| format!("<{g}>"));
    let atom = |row: &[String; 3]| {
        std::iter::once(graph.clone())
            .chain(row.iter().map(|s| {
                if s.starts_with('?') {
                    s.clone()
                } else {
                    format!("<{s}>")
                }
            }))
            .collect()
    };
    if let Some(p) = &ctx.predicate {
        let edge = |s: &str, o: &str| atom(&[s.into(), p.clone(), o.into()]);
        rules.push(Rule {
            rule_id: "transitive".into(),
            head: edge("?x", "?z"),
            body: vec![edge("?x", "?y"), edge("?y", "?z")],
            filters: vec![],
        });
    }
    if let Some(user) = &ctx.rules {
        rules.extend(user.iter().map(|r| Rule {
            rule_id: r.id.clone(),
            head: atom(&r.head),
            body: r.body.iter().map(atom).collect(),
            filters: vec![],
        }));
    }
    Ok(Recipe {
        profile,
        builtin_count,
        rules,
    })
}

// Only admitted IRIs reach this adapter. Document identifiers never
// become paths and never determine the RDF graph.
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

pub(super) fn open(context: &Context, load: Option<&Path>) -> Result<(OntologyEngine, Vec<Rule>)> {
    let Recipe {
        profile,
        builtin_count,
        rules,
    } = recipe(context)?;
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
        OntologyEngine::build(&sources, profile, &rules[builtin_count..])?.0
    };

    // Match the compiler's recipe for already-normalized four-cell atoms.
    // This guards against accidental snapshot mixups. The Pack is still a
    // trusted producer artifact, and Lean checks leaves against the context.
    let meta = engine.pack().metadata();
    ensure!(
        meta.profile_id == profile && meta.fixpoint_reached,
        "expected a complete Pack for the requested profile"
    );
    let tree = format!("{:x}", Sha256::digest(serde_json::to_vec(&docs)?));
    ensure!(
        meta.documents == docs && meta.source_tree_digest == tree,
        "Pack sources differ from replay context"
    );
    let recipe = serde_json::to_vec(&(profile, &rules))?;
    let fingerprint = Sha256::new()
        .chain_update(tree)
        .chain_update(recipe)
        .finalize();
    ensure!(
        meta.semantic_fingerprint == format!("{fingerprint:x}"),
        "Pack rules differ from replay context"
    );
    Ok((engine, rules))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reload_matches_document_contents_and_rule_even_if_order_changes() -> Result<()> {
        let mut ctx = Context {
            profile: "transitive-iri-v1".into(),
            graph: None,
            predicate: Some("urn:p".into()),
            rules: None,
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
        let (built, _) = open(&ctx, None)?;
        built.save_pack(&path)?;
        ctx.sources.reverse();
        let (engine, _) = open(&ctx, Some(&path))?;
        assert_eq!(engine.pack().quad_count(), 3);
        ctx.graph = Some("urn:other".into());
        assert!(open(&ctx, Some(&path)).is_err());
        ctx.graph = None;
        ctx.sources.pop(); // Same facts, but one source of b→c has gone away.
        assert!(open(&ctx, Some(&path)).is_err());
        Ok(())
    }
}
