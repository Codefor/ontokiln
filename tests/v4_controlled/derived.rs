//! Ordered derived assets and the final answer share a single execution budget.
use super::*;
use ontokiln::engine::{
    DerivedOptions,
    controlled::{DerivedRequest, DerivedResponse, query_with_derived},
};
use ontokiln_reasoner::parameters::{Parameter, ValuesTable};

const COPY: &str = "CONSTRUCT { <urn:a> <urn:copy> ?v } WHERE { <urn:a> <urn:p> ?v }";
const NEXT: &str = "SELECT ?s (<urn:next> AS ?p) ?o WHERE { ?s <urn:copy> ?o }";
const FINAL: &str = "SELECT ?v WHERE { <urn:a> <urn:next> ?v } ORDER BY ?v";

fn run(
    engine: &OntologyEngine,
    stages: &[&str],
    text: &str,
    rows: u64,
    facts: u64,
    opts: &Options,
) -> DerivedResponse {
    query_with_derived(
        engine,
        DerivedRequest {
            query: text,
            view: View::Closure,
            parameters: &BTreeMap::new(),
            rdf_bindings: &BTreeMap::new(),
            values: &[],
            derived: DerivedOptions {
                queries: &stages.iter().map(|q| q.to_string()).collect::<Vec<_>>(),
                max_derived_facts: facts,
                max_intermediate_rows: rows,
            },
        },
        opts,
    )
}

#[test]
fn shared_scans_stop_in_the_right_stage_and_never_publish_a_prefix() {
    let engine = engine();
    // The two distinct edges occur once each despite a named-graph duplicate.
    for cap in 0..=6 {
        let r = run(
            &engine,
            &[COPY, NEXT],
            FINAL,
            4,
            4,
            &Options {
                analyze: true,
                max_scan_rows: Some(cap),
                allow_truncation: true,
                ..Default::default()
            },
        );
        let report = r.report;
        assert_eq!(report.total.scan_rows, cap, "{report:?}");
        assert_eq!(report.final_started, cap >= 4);
        assert_eq!(report.derived_stages.len(), if cap < 2 { 1 } else { 2 });
        for (i, stage) in report.derived_stages.iter().enumerate() {
            assert_eq!(stage.index, i + 1);
            assert_eq!(stage.complete, cap >= 2 * stage.index as u64);
            assert_eq!(stage.metrics.scan_rows, 2.min(cap - 2 * i as u64));
            assert!(stage.metrics.explanation.is_some());
        }
        assert_eq!(report.total.explanation.is_some(), cap >= 4);
        if cap < 6 {
            assert_eq!(report.total.status, Status::ScanBudgetExceeded);
            assert!(r.answer.is_none());
        } else {
            assert_eq!(report.total.status, Status::Complete);
            assert_eq!(report.total.solution_rows, 2);
            let expected = json!({"head":{"vars":["v"]},"results":{"bindings":[
                {"v":{"type":"uri","value":"urn:b"}},{"v":{"type":"uri","value":"urn:c"}}
            ]}});
            assert_eq!(
                serde_json::from_slice::<Value>(&r.answer.unwrap()).unwrap(),
                expected
            );
        }
        let check = engine
            .query("ASK { ?s <urn:copy>|<urn:next> ?o }", View::Closure)
            .unwrap();
        assert_eq!(
            serde_json::from_slice::<Value>(&check).unwrap()["boolean"],
            false
        );
    }
}

#[test]
fn duplicates_cost_visits_and_only_final_solutions_may_be_truncated() {
    let engine = engine();
    let opt = Options {
        max_rows: Some(1),
        allow_truncation: true,
        ..Default::default()
    };
    for (rows, facts, reason) in [(5, 4, "intermediate row limit"), (6, 3, "fact limit")] {
        let r = run(&engine, &[COPY, COPY, NEXT], FINAL, rows, facts, &opt);
        assert_eq!(r.report.total.status, Status::Failed);
        assert!(r.report.total.error.unwrap().contains(reason));
        assert!(!r.report.final_started && r.answer.is_none());
        let stages = &r.report.derived_stages;
        assert_eq!(stages.len(), 3);
        assert_eq!(
            (stages[1].intermediate_rows, stages[1].distinct_facts),
            (2, 0)
        );
        assert!(!stages[2].complete);
        assert_eq!(
            (stages[2].intermediate_rows, stages[2].distinct_facts),
            (1, 1)
        );
    }
    let r = run(&engine, &[COPY, COPY, NEXT], FINAL, 6, 4, &opt);
    assert_eq!(r.report.total.status, Status::Truncated);
    assert_eq!(r.report.total.solution_rows, 1);
    assert_eq!(r.report.derived_stages[2].distinct_facts, 2);
    let rows = serde_json::from_slice::<Value>(&r.answer.unwrap()).unwrap();
    assert_eq!(
        rows["results"]["bindings"],
        json!([{"v":{"type":"uri","value":"urn:b"}}])
    );
    let r = run(
        &engine,
        &[COPY, NEXT],
        "ASK { <urn:a> <urn:next> <urn:c> }",
        4,
        4,
        &Options {
            max_rows: Some(0),
            ..Default::default()
        },
    );
    assert_eq!(r.report.total.status, Status::Complete);
    assert_eq!(
        serde_json::from_slice::<Value>(&r.answer.unwrap()).unwrap()["boolean"],
        true
    );
}

#[test]
fn costly_derived_plans_stop_even_before_the_first_temporary_fact() {
    let engine = engine();
    let product = "CONSTRUCT { <urn:r> <urn:count> ?n } WHERE {
        { SELECT (COUNT(*) AS ?n) WHERE { VALUES ?x { 1 2 3 } VALUES ?y { 4 5 6 } } } }";
    let sorted = "SELECT ?s (<urn:copy> AS ?p) ?o WHERE { ?s <urn:p> ?o } ORDER BY ?o";
    let path = "CONSTRUCT { <urn:a> <urn:copy> ?o } WHERE { <urn:a> <urn:p>+ ?o }";
    for (q, opts, stop) in [
        (
            product,
            Options {
                max_join_candidates: Some(2),
                ..Default::default()
            },
            Status::JoinBudgetExceeded,
        ),
        (
            product,
            Options {
                max_plan_rows: Some(0),
                ..Default::default()
            },
            Status::PlanBudgetExceeded,
        ),
        (
            sorted,
            Options {
                max_sort_comparisons: Some(0),
                ..Default::default()
            },
            Status::SortBudgetExceeded,
        ),
        (
            sorted,
            Options {
                max_buffered_rows: Some(0),
                ..Default::default()
            },
            Status::BufferBudgetExceeded,
        ),
        (
            path,
            Options {
                max_path_steps: Some(0),
                ..Default::default()
            },
            Status::PathBudgetExceeded,
        ),
    ] {
        let r = run(&engine, &[q, "INVALID"], "ASK {}", 100, 100, &opts);
        assert_eq!(r.report.total.status, stop, "{r:?}");
        assert_eq!(r.report.derived_stages.len(), 1);
        assert_eq!(r.report.derived_stages[0].intermediate_rows, 0);
        assert!(!r.report.final_started && r.answer.is_none());
    }
    let r = run(
        &engine,
        &[product],
        "ASK { <urn:r> <urn:count> 9 }",
        1,
        1,
        &Options::default(),
    );
    assert_eq!(r.report.total.status, Status::Complete);
    assert_eq!(
        serde_json::from_slice::<Value>(&r.answer.unwrap()).unwrap()["boolean"],
        true
    );
}

#[test]
fn bad_inputs_never_reuse_a_prior_plan_or_run_later_queries() {
    let engine = engine();
    let opt = Options {
        analyze: true,
        ..Default::default()
    };
    for q in [
        "ASK {}",
        "CONSTRUCT {} FROM <urn:g> WHERE {}",
        "SELECT ?s ?p ?o WHERE { SERVICE <urn:remote> { ?s ?p ?o } }",
        "SELECT ?s ?p WHERE { ?s ?p ?o }",
        "SELECT ?s ?p ?o WHERE { VALUES (?s ?p ?o) { (<urn:s> <urn:p> UNDEF) } }",
        "SELECT ?s ?p ?o WHERE { VALUES (?s ?p ?o) { (1 <urn:p> 2) } }",
    ] {
        let r = run(&engine, &[COPY, q, NEXT], FINAL, 100, 100, &opt);
        assert_eq!(r.report.total.status, Status::Failed, "{r:?}");
        assert!(
            r.report.total.explanation.is_none() && !r.report.final_started && r.answer.is_none()
        );
        assert_eq!(r.report.derived_stages.len(), 2);
        assert!(r.report.derived_stages[0].complete && !r.report.derived_stages[1].complete);
        if q.starts_with("ASK") {
            assert!(r.report.derived_stages[1].metrics.explanation.is_none());
        }
    }
    let r = run(&engine, &[COPY], "CONSTRUCT {} WHERE {}", 100, 100, &opt);
    assert_eq!(r.report.total.status, Status::Failed);
    assert!(r.report.final_started && r.report.total.explanation.is_none() && r.answer.is_none());
    let r = run(&engine, &[COPY; 33], FINAL, 100, 100, &opt);
    assert_eq!(r.report.total.status, Status::Failed);
    assert!(r.report.derived_stages.is_empty() && r.answer.is_none());
    let opt = Options {
        timeout: Some(Duration::ZERO),
        ..Default::default()
    };
    let timed = run(&engine, &[COPY], FINAL, 100, 100, &opt);
    assert_eq!(timed.report.total.status, Status::TimedOut);
    assert!(timed.report.derived_stages.is_empty() && timed.answer.is_none());
    opt.cancellation.cancel();
    let cancelled = run(&engine, &[COPY], FINAL, 100, 100, &opt);
    assert_eq!(cancelled.report.total.status, Status::Cancelled);
    assert!(cancelled.report.derived_stages.is_empty() && cancelled.answer.is_none());
}

#[test]
fn parameters_initial_variables_and_values_keep_the_ordinary_contract() {
    let engine = engine();
    let iri = |value: &str| Parameter::Iri {
        value: value.into(),
    };
    let parameters = BTreeMap::from([("predicate".into(), iri("urn:via"))]);
    let rdf_bindings = BTreeMap::from([("root".into(), "<urn:a>".into())]);
    let values = [ValuesTable {
        variables: vec!["wanted".into()],
        rows: vec![vec![Some(iri("urn:b"))]; 2],
    }];
    let stages = ["SELECT ?s (<urn:ontokiln:param:predicate> AS ?p) ?o WHERE {
        VALUES ?wanted {} ?s <urn:p> ?o FILTER(?s = ?root && ?o = ?wanted)
    }"
    .to_owned()];
    let query = "SELECT ?item WHERE { VALUES ?wanted {} ?root <urn:ontokiln:param:predicate> ?item FILTER(?item = ?wanted) }";
    let derived = DerivedOptions {
        queries: &stages,
        max_derived_facts: 1,
        max_intermediate_rows: 2,
    };
    let baseline = engine
        .query_with_derived(
            query,
            View::Asserted,
            &parameters,
            &rdf_bindings,
            &values,
            derived,
        )
        .unwrap();
    let r = query_with_derived(
        &engine,
        DerivedRequest {
            query,
            view: View::Asserted,
            parameters: &parameters,
            rdf_bindings: &rdf_bindings,
            values: &values,
            derived,
        },
        &Options::default(),
    );
    assert_eq!(r.report.total.status, Status::Complete, "{r:?}");
    let answer = r.answer.unwrap();
    assert_eq!(answer, baseline);
    let row = json!({"item":{"type":"uri","value":"urn:b"}});
    assert_eq!(
        serde_json::from_slice::<Value>(&answer).unwrap(),
        json!({"head":{"vars":["item"]},"results":{"bindings":[row,row]}})
    );
    let stage = &r.report.derived_stages[0];
    assert_eq!((stage.intermediate_rows, stage.distinct_facts), (2, 1));

    for (bytes, expected) in [
        (answer.len(), Status::Complete),
        (answer.len() - 1, Status::OutputBudgetExceeded),
    ] {
        let response = query_with_derived(
            &engine,
            DerivedRequest {
                query,
                view: View::Asserted,
                parameters: &parameters,
                rdf_bindings: &rdf_bindings,
                values: &values,
                derived,
            },
            &Options {
                max_output_bytes: Some(bytes),
                ..Default::default()
            },
        );
        assert!(response.report.final_started && response.report.derived_stages[0].complete);
        assert_eq!(response.report.total.status, expected);
        assert_eq!(
            response.answer.as_deref(),
            (expected == Status::Complete).then_some(answer.as_slice())
        );
    }
}

#[test]
fn private_blank_scopes_and_named_graph_visibility_survive_concurrent_requests() {
    let engine = engine();
    let blank = "CONSTRUCT { _:a <urn:edge> <urn:b> } WHERE {}";
    let alias = "SELECT ?s (<urn:check> AS ?p) ?o WHERE { ?s <urn:edge> ?o }";
    let q = "SELECT (COUNT(DISTINCT ?s) AS ?count) WHERE {
        ?s <urn:edge> ?o ; <urn:check> ?o . FILTER(isBlank(?s))
        FILTER NOT EXISTS { GRAPH ?g { ?s <urn:edge> ?o } }
    }";
    std::thread::scope(|scope| {
        for i in 0..8 {
            let engine = &engine;
            scope.spawn(move || {
                let n = i % 3 + 1;
                let mut chain = vec![blank; n];
                chain.push(alias);
                let opts = Options {
                    max_scan_rows: if i == 7 { Some(0) } else { None },
                    ..Default::default()
                };
                let r = run(engine, &chain, q, 10, 10, &opts);
                if i == 7 {
                    assert_eq!(r.report.total.status, Status::ScanBudgetExceeded);
                    assert!(r.answer.is_none());
                } else {
                    assert_eq!(r.report.total.status, Status::Complete);
                    let answer = serde_json::from_slice::<Value>(&r.answer.unwrap()).unwrap();
                    assert_eq!(
                        answer["results"]["bindings"][0]["count"]["value"],
                        n.to_string()
                    );
                }
            });
        }
    });
    let r = run(
        &engine,
        &[],
        "ASK { ?s <urn:edge> ?o }",
        0,
        0,
        &Options::default(),
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&r.answer.unwrap()).unwrap()["boolean"],
        false
    );
}

#[test]
fn cli_orders_assets_and_keeps_diagnostics_off_stdout() {
    use std::process::Command;
    let dir = tempdir().unwrap();
    let file = |name: &str, text: &str| {
        let path = dir.path().join(name);
        fs::write(&path, text).unwrap();
        path
    };
    let pack = dir.path().join("data.pack");
    engine().save_pack(&pack).unwrap();
    let first = file("first.rq", COPY);
    let second = file("second.rq", NEXT);
    let final_query = file("read.rq", FINAL);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_ontokiln"));
    cmd.arg("query")
        .arg("--pack")
        .arg(pack)
        .arg("--query")
        .arg(final_query)
        .arg("--derived")
        .arg(first)
        .arg("--derived")
        .arg(second)
        .arg("--analyze")
        .args(["--max-derived-facts", "4", "--max-intermediate-rows", "4"]);
    let success = cmd.output().unwrap();
    assert!(success.status.success(), "{:?}", success.stderr);
    let answer: Value = serde_json::from_slice(&success.stdout).unwrap();
    assert_eq!(answer["results"]["bindings"].as_array().unwrap().len(), 2);
    let report: Value = serde_json::from_slice(&success.stderr).unwrap();
    assert_eq!(report["status"], "complete");
    assert_eq!(report["derived_stages"][1]["distinct_facts"], 2);
    assert_eq!(report["final_started"], true);
    let failure = cmd.args(["--max-scan-rows", "2"]).output().unwrap();
    assert_eq!(failure.status.code(), Some(2));
    assert!(failure.stdout.is_empty());
    let report: Value = serde_json::from_slice(&failure.stderr).unwrap();
    assert_eq!(report["status"], "scan_budget_exceeded");
    assert_eq!(report["derived_stages"][1]["complete"], false);
    assert_eq!(report["final_started"], false);
}

#[test]
fn per_stage_join_counts_accumulate_but_peak_buffers_are_not_summed() {
    let engine = engine();
    let aggregate = "CONSTRUCT { <urn:r> <urn:count> ?n } WHERE {
        { SELECT (COUNT(*) AS ?n) WHERE { VALUES ?x { 1 2 3 } VALUES ?y { 4 5 6 } } } }";
    let text = "ASK { <urn:r> <urn:count> 9 }";
    let first = run(&engine, &[aggregate], text, 1, 1, &Options::default());
    let per = first.report.derived_stages[0].metrics.join_candidates;
    let peak = first.report.total.peak_buffered_rows;
    assert!(per > 0 && peak > 0);
    for cap in [2 * per - 1, 2 * per] {
        let r = run(
            &engine,
            &[aggregate, aggregate],
            text,
            2,
            1,
            &Options {
                max_join_candidates: Some(cap),
                max_buffered_rows: Some(peak),
                ..Default::default()
            },
        );
        assert_eq!(r.report.total.join_candidates, cap);
        assert_eq!(r.report.total.peak_buffered_rows, peak);
        assert_eq!(r.report.derived_stages.len(), 2);
        assert_eq!(
            r.report.derived_stages[1].metrics.join_candidates,
            cap - per
        );
        if cap == 2 * per {
            assert_eq!(r.report.total.status, Status::Complete);
            assert!(r.answer.is_some());
        } else {
            assert_eq!(r.report.total.status, Status::JoinBudgetExceeded);
            assert!(!r.report.final_started && r.answer.is_none());
        }
    }
}

#[test]
fn derived_runtime_limit_stops_either_stage_and_retries_without_publishing() {
    use ontokiln::engine::controlled::{
        RuntimeLimit, RuntimeOptions, query_with_derived_with_runtime_limits,
    };
    let engine = engine();
    let stages = [r#"SELECT (<urn:a> AS ?s) (<urn:joined> AS ?p)
        (GROUP_CONCAT(?v; SEPARATOR="") AS ?o) WHERE { VALUES ?v { "ab" "cd" } }"#
        .to_owned()];
    let text = r#"SELECT (STRLEN(GROUP_CONCAT(?o; SEPARATOR=":")) AS ?n)
        WHERE { <urn:a> <urn:joined> ?o VALUES ?repeat { 0 1 } }"#;
    let mut options = RuntimeOptions::default();
    for (cap, final_started, peak) in [(3, false, 2), (8, true, 4), (9, true, 9)] {
        options.max_group_concat_bytes = Some(cap);
        let output = query_with_derived_with_runtime_limits(
            &engine,
            DerivedRequest {
                query: text,
                view: View::Closure,
                parameters: &BTreeMap::new(),
                rdf_bindings: &BTreeMap::new(),
                values: &[],
                derived: DerivedOptions {
                    queries: &stages,
                    max_derived_facts: 1,
                    max_intermediate_rows: 1,
                },
            },
            &options,
        );
        assert_eq!(
            output.response.report.final_started, final_started,
            "{output:?}"
        );
        assert_eq!(output.runtime.peak_group_concat_bytes, peak, "{output:?}");
        if cap == 9 {
            let answer: Value = serde_json::from_slice(&output.response.answer.unwrap()).unwrap();
            assert_eq!(answer["results"]["bindings"][0]["n"]["value"], "9");
            assert_eq!(output.response.report.total.status, Status::Complete);
            assert_eq!(output.runtime.exhausted, None);
        } else {
            assert_eq!(
                output.response.report.total.status,
                Status::BufferBudgetExceeded
            );
            assert_eq!(
                output.runtime.exhausted,
                Some(RuntimeLimit::GroupConcatBytes)
            );
            assert!(output.response.answer.is_none());
        }
        let retained = engine
            .query("ASK { <urn:a> <urn:joined> ?o }", View::Closure)
            .unwrap();
        let answer: Value = serde_json::from_slice(&retained).unwrap();
        assert_eq!(answer["boolean"], false);
    }
}

#[test]
fn shared_work_does_not_reset_at_an_overlay_boundary() {
    use ontokiln::engine::controlled::{RuntimeOptions, query_with_derived_with_runtime_limits};
    let engine = engine();
    let queries = [COPY.to_owned(), NEXT.to_owned()];
    let execute = |cap| {
        let mut options = RuntimeOptions::default();
        options.max_total_work = cap;
        query_with_derived_with_runtime_limits(
            &engine,
            DerivedRequest {
                query: FINAL,
                view: View::Closure,
                parameters: &BTreeMap::new(),
                rdf_bindings: &BTreeMap::new(),
                values: &[],
                derived: DerivedOptions {
                    queries: &queries,
                    max_derived_facts: 10,
                    max_intermediate_rows: 10,
                },
            },
            &options,
        )
    };
    let witness = execute(None);
    assert_eq!(witness.response.report.total.status, Status::Complete);
    let n = usize::try_from(witness.total_work()).unwrap();
    assert_eq!(execute(Some(n)).response.answer, witness.response.answer);
    let short = execute(Some(n - 1));
    assert!(short.response.report.final_started && short.response.answer.is_none());
    assert_eq!(
        short.response.report.total.error.as_deref(),
        Some("TOTAL_WORK_EXCEEDED")
    );
    assert_eq!(short.total_work(), (n - 1) as u128);
}
