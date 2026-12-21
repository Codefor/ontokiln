//! Exercise the public SDK. Print observations only. The independent Lean
//! consumer owns the expected answers, including which calls must fail.
use anyhow::Result;
use ontokiln::{
    artifact, delivery, diff,
    engine::{DerivedOptions, OntologyEngine, controlled, explain, provenance},
    identity, scenario,
};
use ontokiln_compiler::{
    Rule, Source,
    v4::{SourceSelection, prepare_sources},
};
use ontokiln_pack::v4::View;
use ontokiln_reasoner::parameters::{Parameter, ValuesTable};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path};

const PROFILE: &str = "datalog-v1";
const SELECT: &str = "SELECT ?s WHERE { ?s <urn:linked> ?o } ORDER BY ?s";
const BOUND: &str = "SELECT ?s WHERE { ?s <urn:linked> ?o } ORDER BY ?s";
const TEMP: &str = "ASK { <urn:a> <urn:temp> <urn:y> }";
const STEP: &str = "CONSTRUCT { ?s <urn:temp> <urn:y> } WHERE { ?s <urn:linked> <urn:y> }";

fn source(dir: &Path, id: &str, body: &str) -> Result<Source> {
    let path = dir.join(id);
    fs::write(&path, body)?;
    Ok(Source {
        path,
        document_id: id.into(),
        format: "trig".into(),
        expected_sha256: format!("{:x}", Sha256::digest(body)),
        base_iri: None,
    })
}

fn parse(bytes: Vec<u8>) -> Result<Value> {
    Ok(serde_json::from_slice(&bytes)?)
}

fn response(status: controlled::Status, answer: Option<Vec<u8>>) -> Result<Value> {
    Ok(json!({"status": status, "answer": answer.map(parse).transpose()?}))
}

fn observe(e: &OntologyEngine, shapes: &[Source]) -> Result<Value> {
    let p = e.pack();
    let physical = (0..p.quad_count())
        .map(|i| {
            let terms = p.quad(i).unwrap().map(|id| p.term(id));
            let docs = p
                .sources(i)
                .unwrap()
                .iter()
                .map(|&n| &p.metadata().documents[n as usize].document_id)
                .collect::<Vec<_>>();
            json!([terms, p.is_asserted(i), docs])
        })
        .collect::<Vec<_>>();
    let mut answers = Vec::new();
    for v in [View::Asserted, View::Inferred, View::Closure] {
        answers.push(parse(e.query(SELECT, v)?)?);
    }
    let vars = BTreeMap::from([("o".to_string(), "<urn:y>".to_string())]);
    let params = BTreeMap::new();
    let view = View::Closure;
    let bound = parse(e.query_bound(BOUND, view, &params, &vars, &[])?)?;
    let lateral = parse(e.query(
        "SELECT ?s WHERE { VALUES ?o { <urn:y> } LATERAL { ?s <urn:linked> ?o } } ORDER BY ?s",
        view,
    )?)?;
    let named = parse(e.query(
        "SELECT ?s WHERE { GRAPH <urn:g> { ?s <urn:base> <urn:x> } }",
        view,
    )?)?;
    let text = "SELECT ?s WHERE { VALUES ?o {} ?s <urn:ontokiln:param:p> ?o } ORDER BY ?s";
    let mut table = ValuesTable {
        variables: vec!["o".into()],
        rows: vec![
            vec![Some(Parameter::Iri {
                value: "urn:y".into(),
            })],
            vec![None],
            vec![Some(Parameter::Iri {
                value: "urn:y".into(),
            })],
        ],
    };
    let predicate = BTreeMap::from([(
        "p".into(),
        Parameter::Iri {
            value: "urn:linked".into(),
        },
    )]);
    let run_table = |p, t: &ValuesTable| {
        e.query_bound(text, view, p, &BTreeMap::new(), std::slice::from_ref(t))
    };
    let with_table = parse(run_table(&predicate, &table)?)?;
    let missing_parameter = run_table(&params, &table).is_ok();
    table.rows[0].push(None);
    let bad_table = run_table(&predicate, &table).is_ok();
    let stages = [STEP.into()];
    let derived = DerivedOptions {
        queries: &stages,
        max_derived_facts: 1,
        max_intermediate_rows: 1,
    };
    let staged =
        parse(e.query_with_derived(TEMP, view, &params, &BTreeMap::new(), &[], derived)?)?;
    let empty = BTreeMap::new();
    let limits = controlled::Options::default();
    let chain = controlled::query_with_derived(
        e,
        controlled::DerivedRequest {
            query: TEMP,
            view,
            parameters: &params,
            rdf_bindings: &empty,
            values: &[],
            derived,
        },
        &limits,
    );
    let cb = controlled::query_bound(e, BOUND, view, &params, &vars, &[], &limits);
    let validation = e.validate_shape_sources(shapes, None, None, 64)?;
    Ok(json!({
        "physical": physical, "answers": answers, "bound": bound, "lateral": lateral,
        "named": named, "with_table": with_table, "bad_table": bad_table,
        "missing_parameter": missing_parameter,
        "bound_controlled": response(cb.report.status, cb.answer)?,
        "staged": staged, "chain": response(chain.report.total.status, chain.answer)?,
        "asset": String::from_utf8(e.derived_query(STEP, view)?)?,
        "after": parse(e.query(TEMP, view)?)?,
        "embedded": e.validate(None,None,None,64)?,
        "validation": validation,
        "diagnostic": provenance::validate(e, Some(shapes),None,None,64)?,
    }))
}

fn controls(e: &OntologyEngine) -> Result<Vec<Value>> {
    let base = controlled::Options::default;
    let cancelled = base();
    cancelled.cancellation.cancel();
    let opts = [
        base(),
        controlled::Options {
            max_rows: Some(1),
            ..base()
        },
        controlled::Options {
            max_rows: Some(1),
            allow_truncation: true,
            ..base()
        },
        cancelled,
        controlled::Options {
            max_scan_rows: Some(0),
            ..base()
        },
        controlled::Options {
            timeout: Some(std::time::Duration::ZERO),
            ..base()
        },
    ];
    let mut observations = Vec::new();
    for opt in &opts {
        let out = controlled::query(e, SELECT, View::Closure, opt);
        observations.push(response(out.report.status, out.answer)?);
    }
    let out = controlled::query(e, "SELECT WHERE {", View::Closure, &base());
    observations.push(response(out.report.status, out.answer)?);
    let ask = controlled::query(
        e,
        "ASK {}",
        View::Closure,
        &controlled::Options {
            max_rows: Some(0),
            ..base()
        },
    );
    observations.push(response(ask.report.status, ask.answer)?);
    for (text, opt) in [
        (
            SELECT,
            controlled::Options {
                max_plan_rows: Some(0),
                ..base()
            },
        ),
        (
            "SELECT ?x ?y WHERE { VALUES ?x { 1 2 } LATERAL { BIND(?x + 1 AS ?y) } }",
            controlled::Options {
                max_join_candidates: Some(0),
                ..base()
            },
        ),
        (
            "SELECT ?o WHERE { <urn:a> <urn:base>+ ?o }",
            controlled::Options {
                max_path_steps: Some(0),
                ..base()
            },
        ),
        (
            SELECT,
            controlled::Options {
                max_sort_comparisons: Some(0),
                ..base()
            },
        ),
        (
            SELECT,
            controlled::Options {
                max_buffered_rows: Some(0),
                allow_truncation: true,
                ..base()
            },
        ),
    ] {
        let out = controlled::query(e, text, View::Closure, &opt);
        observations.push(response(out.report.status, out.answer)?);
    }
    Ok(observations)
}

// Independent observations of the files, outside inspect, manifest and diff.
fn image(path: &Path) -> Result<Value> {
    let bytes = fs::read(path)?;
    Ok(json!({"bytes": bytes.len(), "sha256": format!("{:x}", Sha256::digest(&bytes))}))
}

fn main() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let before = source(
        dir,
        "data",
        "<urn:a> <urn:base> <urn:x>, <urn:y> . <urn:b> <urn:base> <urn:x> .",
    )?;
    let shared = source(
        dir,
        "other",
        "<urn:a> a <urn:Wanted> . <urn:a> <urn:base> <urn:x> . <urn:g> { <urn:a> <urn:base> <urn:x> }",
    )?;
    let shapes = [source(dir, "constraints", "@prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:shape> a sh:PropertyShape ; sh:targetNode <urn:a> ; sh:path <urn:linked> ; sh:minCount 2 .")?];
    let direct_shapes = [source(dir, "sources-shape", "@prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:probe> a sh:PropertyShape ; sh:targetNode <urn:a> ; sh:path <urn:base> ; sh:nodeKind sh:Literal .")?];
    let rules = [Rule {
        rule_id: "link".into(),
        body: vec![vec!["?s".into(), "<urn:base>".into(), "?o".into()]],
        head: vec!["?s".into(), "<urn:linked>".into(), "?o".into()],
        filters: vec![],
    }];
    let docs = [before, shared.clone()];
    let (old, _) = OntologyEngine::build(&docs, PROFILE, &rules)?;
    let (measured, _, _) = delivery::build(&docs, PROFILE, &rules)?;
    let prepared = prepare_sources(&docs)?;
    let selection = SourceSelection {
        predicates: [("urn:base".into(), None)].into(),
        subject_types: [("urn:base".into(), ["urn:Wanted".into()].into())].into(),
        ..SourceSelection::default()
    };
    let projection = prepared.project(&selection, 100)?;
    let rejected_projection = prepared.project(&selection, 0).is_err();
    let prefix = prepare_sources(&docs[..1])?;
    let (prepared_engine, _) = OntologyEngine::build_prepared(prefix, &docs[1..], PROFILE, &rules)?;
    let path = dir.join("old.pack");
    old.save_pack(&path)?;
    let overwritten = old.save_pack(&path).is_ok();
    let manifest = serde_json::to_value(artifact::describe_pack(&path, &identity::kernel())?)?;
    artifact::validate_manifest(&manifest)?;
    let checked = OntologyEngine::load_pack_with_manifest(&path, &manifest)?;
    let plain = OntologyEngine::load_pack(&path)?;
    let from = OntologyEngine::from_pack(artifact::load_pack(&path, &manifest)?)?;
    let recipe = delivery::Recipe::new(checked.pack(), &rules)?;
    let reader = recipe.explainer(checked.pack())?;
    let goal = explain::Fact(
        None,
        "<urn:a>".into(),
        "<urn:linked>".into(),
        "<urn:y>".into(),
    );
    let proof = reader.explain(&goal, explain::Limits::default())?;
    let direct = explain::Explainer::new(checked.pack(), &rules)?;
    let direct_verified = direct.verify(&goal, &proof, 64).is_ok();
    let last = proof.steps.last().map(explain::Step::fact);
    let verified = reader.verify(&goal, &proof, 64).is_ok();
    let mut wrong = goal.clone();
    wrong.3 = "<urn:x>".into();
    let wrong_target = reader.verify(&wrong, &proof, 64).is_ok();
    let observation = |e| observe(e, &shapes);
    let originals = [&old, &measured, &prepared_engine, &plain, &checked, &from]
        .into_iter()
        .map(observation)
        .collect::<Result<Vec<_>>>()?;

    let next = [
        source(
            dir,
            "data",
            "<urn:a> <urn:base> <urn:x> ; <urn:linked> <urn:x> . <urn:c> <urn:base> <urn:y> .",
        )?,
        shared,
    ];
    let stale_digest = OntologyEngine::build(&docs, PROFILE, &rules).is_ok();
    let (new, _, _) = delivery::rebuild(&plain, &next, PROFILE, &rules)?;
    let (observed, _, _, _) = delivery::rebuild_observed(&plain, &next, PROFILE, &rules)?;
    let (fresh, _) = OntologyEngine::build(&next, PROFILE, &rules)?;
    let new_path = dir.join("new.pack");
    new.save_pack(&new_path)?;
    let wrong_manifest = OntologyEngine::load_pack_with_manifest(&new_path, &manifest).is_ok();
    let rebuilt = [
        &new,
        &observed,
        &fresh,
        &OntologyEngine::load_pack(&new_path)?,
    ]
    .into_iter()
    .map(observation)
    .collect::<Result<Vec<_>>>()?;
    let new_recipe = delivery::Recipe::new(new.pack(), &rules)?;
    let queries = [("linked".into(), SELECT.into())];
    let plan = diff::Plan {
        queries: &queries,
        samples: 1,
        recipes: Some((&recipe, &new_recipe)),
        shapes: Some(diff::Shapes::External(&shapes, &shapes)),
        ..diff::Plan::default()
    };
    let delta = diff::compare(&plain, &new, &plan)?;
    let q = dir.join("linked.rq");
    fs::write(&q, SELECT)?;
    let prior = dir.join("old.json");
    let current = dir.join("new.json");
    fs::write(&prior, serde_json::to_vec(&recipe)?)?;
    fs::write(&current, serde_json::to_vec(&new_recipe)?)?;
    let recovered_recipe = delivery::Recipe::read(&prior)?;
    let recovered = recovered_recipe
        .explainer(old.pack())?
        .verify(&goal, &proof, 64)
        .is_ok();
    let file_delta = diff::compare_files(
        &path,
        &new_path,
        &diff::Files {
            query: vec![q],
            before_shapes: vec![shapes[0].path.clone()],
            after_shapes: vec![shapes[0].path.clone()],
            embedded: false,
            before_recipe: Some(prior),
            after_recipe: Some(current),
            samples: 1,
            max_rows: 100,
        },
    )?;
    let ask = "ASK { <urn:a> <urn:linked> <urn:y> }";
    let ask_delta = diff::compare_answers(
        &parse(old.query(ask, View::Closure)?)?,
        &parse(new.query(ask, View::Closure)?)?,
        0,
    )?;
    let partial = diff::Plan {
        options: controlled::Options {
            max_rows: Some(1),
            allow_truncation: true,
            ..Default::default()
        },
        ..plan
    };
    let req: scenario::Request = serde_json::from_value(json!({"program":{
        "input_predicate":"<urn:input>", "domains":{"<urn:key>":["<urn:a>","<urn:c>"]},
        "query":"ASK { <urn:key> <urn:input> ?s . ?s <urn:linked> <urn:y> }"
    }}))?;
    let limits = scenario::Limits::default();
    let report = scenario::evaluate(&old, &req, View::Closure, &limits)?;
    // Both completions bind one input triple. Each fits alone, at most
    // two fit together. No report is publishable after the second fails.
    let run = |l| scenario::evaluate(&old, &req, View::Closure, &l).is_ok();
    let exact = scenario::Limits {
        max_worlds: 2,
        max_derived_facts: 2,
        max_intermediate_rows: 2,
        ..limits.clone()
    };
    let cancelled = scenario::Limits::default();
    cancelled.query.cancellation.cancel();
    let budgets = [
        run(exact.clone()),
        run(scenario::Limits {
            max_worlds: 1,
            ..exact.clone()
        }),
        run(scenario::Limits {
            max_derived_facts: 1,
            ..exact.clone()
        }),
        run(scenario::Limits {
            max_intermediate_rows: 1,
            ..exact
        }),
        run(cancelled),
    ];
    let mut wrong_rules = recipe.clone();
    wrong_rules.rules[0].head[1] = "<urn:other>".into();
    // Reconstruct the documented identity from the fixture, without reading
    // either digest out of the scenario result.
    let version = format!(
        "{:x}",
        Sha256::digest(serde_json::to_vec(&(
            "ontokiln-scenario/v1",
            old.pack().metadata(),
            "closure",
            &req.program,
        ))?)
    );
    let request_digest = format!(
        "{:x}",
        Sha256::digest(serde_json::to_vec(&(
            &version, &req.known, &req.facts, req.trace,
        ))?)
    );
    let trace = json!({
        "files": {"before": image(&path)?, "after": image(&new_path)?},
        "shape_digest": shapes[0].expected_sha256,
        "expected_version": version, "expected_request_digest": request_digest,
        "scenario_delivery": budgets, "recipe": recipe,
        "source_diagnostic": provenance::validate(&old, Some(&direct_shapes), None, None, 64)?,
        "inspect": identity::inspect(&path)?, "schema": artifact::schema(), "manifest": manifest,
        "last": last, "direct_verified": direct_verified, "recovered": recovered,
        "file_diff": file_delta, "ask_diff": ask_delta,
        "originals": originals, "rebuilt": rebuilt, "projection": projection,
        "controls": controls(&old)?, "diff": delta, "proof": proof, "request": req,
        "before_metadata": old.pack().metadata(), "after_metadata": new.pack().metadata(),
        "scenario": report, "verified": verified, "kernel": identity::kernel(),
        "scenario_verified": scenario::verify(&old, &req, View::Closure, &limits, &report).is_ok(),
        "full_verified": delivery::verify_rebuild(&new, &next, PROFILE, &rules).is_ok(),
        "must_reject": {
            "stale_digest": stale_digest, "overwrite": overwritten, "other_pack": wrong_manifest,
            "other_target": wrong_target, "invalid_projection": !rejected_projection,
            "stale_recipe": recipe.explainer(new.pack()).is_ok(),
            "altered_rules": wrong_rules.explainer(old.pack()).is_ok(),
            "stale_rebuild": delivery::verify_rebuild(&old, &next, PROFILE, &rules).is_ok(),
            "truncated_comparison": diff::compare(&old, &new, &partial).is_ok(),
            "stale_scenario": scenario::verify(&new, &req, View::Closure, &limits, &report).is_ok(),
            "zero_depth": old.validate_shape_sources(&shapes, None, None, 0).is_ok()
        }
    });
    println!("{trace}");
    Ok(())
}
