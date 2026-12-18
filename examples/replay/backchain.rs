//! Project the Pack explainer's certificate into the smaller independent
//! IRI-only Lean checker format. The transitive shortest-path mode is separate.
use super::{Fact, Failure, Step, iri};
use anyhow::{Context, Result};
use ontokiln::engine::explain::{self, Explainer};
use ontokiln_compiler::Rule;
use ontokiln_pack::v4::PackV4;
#[cfg(test)]
use ontokiln_pack::v4::View;

pub(super) const MAX_VISITS: usize = 65_536;

impl From<explain::Error> for Failure {
    fn from(error: explain::Error) -> Self {
        match error {
            explain::Error::NotFound => Self::NotFound,
            explain::Error::Unsupported => Self::Unsupported,
            explain::Error::Exhausted => Self::Exhausted,
            explain::Error::InvalidTarget => Self::Invalid,
            other => Self::Engine(other.into()),
        }
    }
}

pub(super) fn prepare<'a>(pack: &'a PackV4, rules: &[Rule]) -> Result<Explainer<'a>, Failure> {
    let builtins = ontokiln_compiler::v4_materialize::profile_rules(&pack.metadata().profile_id)?;
    let user = rules.get(builtins.len()..).context("incomplete recipe")?;
    Ok(Explainer::new(pack, user)?)
}

fn name(term: String) -> Result<String> {
    term.strip_prefix('<')
        .and_then(|s| s.strip_suffix('>'))
        .filter(|s| iri(s))
        .map(str::to_owned)
        .context("unexpected non-IRI in certificate")
}

fn fact(explain::Fact(g, s, p, o): explain::Fact) -> Result<Fact> {
    Ok((g.map(name).transpose()?, name(s)?, name(p)?, name(o)?))
}

fn convert(step: explain::Step) -> Result<Step> {
    Ok(match step {
        explain::Step::Asserted {
            document_id,
            fact: row,
            ..
        } => Step::Leaf {
            document: document_id,
            fact: fact(row)?,
        },
        explain::Step::Apply {
            rule,
            refs,
            bindings,
            fact: row,
        } => {
            let mut bindings = bindings
                .into_iter()
                .map(|(slot, value)| {
                    let key = slot.strip_prefix('?').context("invalid slot")?;
                    Ok((
                        key.to_owned(),
                        name(value.context("unexpected default graph slot")?)?,
                    ))
                })
                .collect::<Result<Vec<_>>>()?;
            bindings.sort_unstable();
            Step::Apply {
                rule,
                refs,
                bindings,
                fact: fact(row)?,
            }
        }
    })
}

pub(super) fn derive(
    engine: &Explainer<'_>,
    (g, s, p, o): &Fact,
    max_steps: usize,
    max_visits: usize,
) -> Result<Vec<Step>, Failure> {
    let target = explain::Fact(
        g.as_ref().map(|v| format!("<{v}>")),
        format!("<{s}>"),
        format!("<{p}>"),
        format!("<{o}>"),
    );
    let proof = engine.explain(
        &target,
        explain::Limits {
            max_steps,
            max_visits,
        },
    )?;
    engine.verify(&target, &proof, max_steps)?;
    Ok(proof
        .steps
        .into_iter()
        .map(convert)
        .collect::<Result<Vec<_>>>()?)
}

#[cfg(test)]
fn explain(
    pack: &PackV4,
    rules: &[Rule],
    root: usize,
    limit: usize,
    visits: usize,
) -> Result<Vec<Step>, Failure> {
    let goal = super::fact(pack, pack.quad(root).context("invalid root")?)?;
    derive(&prepare(pack, rules)?, &goal, limit, visits)
}

#[test]
fn a_cycle_in_the_closure_is_not_a_source() -> Result<()> {
    use super::{ids, lookup, parse_context, scope, snapshot};
    let context = parse_context(
        br#"{
        "profile":"datalog-iri-v1","graph":null,
        "sources":[["D",[null,"urn:a","urn:p","urn:b"]]],
        "rules":[
          {"id":"last","head":["?x","urn:r","?y"],"body":[["?x","urn:q","?y"]]},
          {"id":"cycle","head":["?x","urn:q","?y"],"body":[["?x","urn:r","?y"]]},
          {"id":"base","head":["?x","urn:q","?y"],"body":[["?x","urn:p","?y"]]}
        ]}"#,
    )
    .unwrap();
    let target = (None, "urn:a".into(), "urn:r".into(), "urn:b".into());
    scope(&context, &target).unwrap();
    let (engine, rules) = snapshot::open(&context, None)?;
    let pack = engine.pack();
    let root = lookup(pack, ids(pack, &target).unwrap()).unwrap();
    // Removing the grounding rule after building changes the pinned recipe.
    assert!(matches!(
        explain(pack, &rules[..2], root, 64, MAX_VISITS),
        Err(Failure::Engine(_))
    ));
    // Even the dead-end joins count towards the search budget. The step
    // budget separately bounds how much of the result can be published.
    assert!(matches!(
        explain(pack, &rules, root, 64, 2),
        Err(Failure::Exhausted)
    ));
    assert!(matches!(
        explain(pack, &rules, root, 2, 3),
        Err(Failure::Exhausted)
    ));
    let steps = explain(pack, &rules, root, 3, 3).unwrap();
    assert!(
        matches!(&steps[..], [Step::Leaf { .. }, Step::Apply {rule: base, ..},
        Step::Apply {rule: last, ..}] if base == "base" && last == "last")
    );
    Ok(())
}

#[test]
fn bound_join_needs_two_matches_even_in_a_wide_closure() -> Result<()> {
    use super::{ids, lookup, parse_context, scope, snapshot};
    let mut context = parse_context(
        br#"{
        "profile":"datalog-iri-v1","graph":null,"sources":[],
        "rules":[{"id":"join","head":["?x","urn:r","?y"],
                  "body":[["?x","urn:p","?z"],["?z","urn:q","?y"]]}]
        }"#,
    )
    .unwrap();
    for i in 0..128 {
        context.sources.push((
            "L".into(),
            (None, format!("urn:x{i:03}"), "urn:p".into(), "urn:m".into()),
        ));
        context.sources.push((
            "R".into(),
            (None, "urn:m".into(), "urn:q".into(), format!("urn:y{i:03}")),
        ));
    }
    // Both requested endpoints sort last. Dropping either binding in a
    // lookup would spend the visit budget on unrelated matches.
    let target = (None, "urn:x127".into(), "urn:r".into(), "urn:y127".into());
    scope(&context, &target).unwrap();
    let (engine, rules) = snapshot::open(&context, None)?;
    let pack = engine.pack();
    assert_eq!(
        pack.matching(None, None, None, None, View::Inferred)
            .count(),
        128 * 128
    );
    let root = lookup(pack, ids(pack, &target).unwrap()).unwrap();
    assert!(matches!(
        explain(pack, &rules, root, 3, 1),
        Err(Failure::Exhausted)
    ));
    let steps = explain(pack, &rules, root, 3, 2).unwrap();
    assert_eq!(steps.len(), 3);
    Ok(())
}
