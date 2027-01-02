//! Exercise the same request scope used by validation. The synthetic caller
//! deliberately swallows a stop to test the final publication gate.
use ontokiln_reasoner::v4::controlled::{Execution, NativeShaclStage, RuntimeOptions, Status};

#[test]
fn cancellation_after_a_charge_does_not_consume_the_next_request() {
    for _ in 0..1000 {
        let mut stopped = RuntimeOptions::default();
        stopped.max_total_work = Some(9);
        let reply = Execution::run_with_limits(&stopped, |scope| {
            scope.charge_native_shacl(NativeShaclStage::Graph, 5)?;
            stopped.execution.cancellation.cancel();
            assert!(
                scope
                    .charge_native_shacl(NativeShaclStage::Constraint, 4)
                    .is_err()
            );
            Ok(vec![1])
        });
        assert_eq!(reply.response.report.status, Status::Cancelled);
        assert_eq!(reply.total_work(), 5);
        assert!(reply.response.answer.is_none());
        let mut fresh = RuntimeOptions::default();
        fresh.max_total_work = Some(9);
        let retry = Execution::run_with_limits(&fresh, |scope| {
            scope.charge_native_shacl(NativeShaclStage::Graph, 5)?;
            scope.charge_native_shacl(NativeShaclStage::Constraint, 4)?;
            Ok(vec![2])
        });
        assert_eq!(retry.response.report.status, Status::Complete);
        assert_eq!(retry.response.answer, Some(vec![2]));
        assert_eq!(retry.total_work(), 9);
    }
}

#[test]
fn shared_boundary_is_atomic_and_isolated_across_readers() {
    let barrier = std::sync::Barrier::new(8);
    std::thread::scope(|threads| {
        for limit in 5..13 {
            let barrier = &barrier;
            threads.spawn(move || {
                let mut options = RuntimeOptions::default();
                options.max_total_work = Some(limit);
                barrier.wait();
                let reply = Execution::run_with_limits(&options, |scope| {
                    scope.charge_native_shacl(NativeShaclStage::Graph, 2)?;
                    scope.charge_native_shacl(NativeShaclStage::Constraint, 3)?;
                    let _ = scope.charge_native_shacl(NativeShaclStage::Report, 4);
                    Ok(vec![1])
                });
                if limit < 9 {
                    assert!(reply.total_work_exceeded());
                    assert_eq!(reply.total_work(), 5);
                    assert_eq!(reply.runtime.shacl_report_work, 0);
                    assert!(reply.response.answer.is_none());
                } else {
                    assert_eq!(reply.response.report.status, Status::Complete);
                    assert_eq!(reply.total_work(), 9);
                    assert_eq!(reply.response.answer, Some(vec![1]));
                }
            });
        }
    });
}

#[test]
fn readers_keep_the_old_closure_when_a_different_pack_loads() -> anyhow::Result<()> {
    use ontokiln::engine::OntologyEngine as Engine;
    use ontokiln_compiler::{Rule, Source};
    use ontokiln_pack::v4::View;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::sync::{Arc, Barrier, mpsc};

    fn check(engine: &Engine, expected: &str) -> anyhow::Result<()> {
        for (predicate, view) in [("p", View::Asserted), ("q", View::Inferred)] {
            let query = format!("SELECT ?x WHERE {{ <urn:s> <urn:{predicate}> ?x }}");
            let result: Value = serde_json::from_slice(&engine.query(&query, view)?)?;
            let rows = &result["results"]["bindings"];
            assert_eq!(rows, &json!([{"x":{"type":"uri","value":expected}}]));
        }
        Ok(())
    }

    let dir = tempfile::tempdir()?;
    let rules: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"copy","head":["?x","<urn:q>","?y"],"body":[["?x","<urn:p>","?y"]]}
    ]))?;
    for version in ["old", "new"] {
        let path = dir.path().join("input.ttl");
        let data = format!("<urn:s> <urn:p> <urn:{version}> .");
        std::fs::write(&path, &data)?;
        let source = Source {
            path,
            format: "turtle".into(),
            document_id: "input".into(),
            expected_sha256: format!("{:x}", Sha256::digest(data.as_bytes())),
            base_iri: None,
        };
        Engine::build(&[source], "datalog-v1", &rules)?
            .0
            .save_pack(&dir.path().join(version))?;
    }
    let old = Engine::load_pack(&dir.path().join("old"))?;
    let barrier = Barrier::new(9);
    std::thread::scope(|threads| -> anyhow::Result<()> {
        let mut readers = Vec::new();
        for _ in 0..8 {
            let (tx, rx) = mpsc::channel::<Arc<Engine>>();
            let (barrier, old) = (&barrier, &old);
            let reader = threads.spawn(move || -> anyhow::Result<()> {
                barrier.wait();
                check(old, "urn:old")?;
                let new = rx.recv()?;
                for _ in 0..8 {
                    check(&new, "urn:new")?;
                    check(old, "urn:old")?;
                }
                Ok(())
            });
            readers.push((tx, reader));
        }
        barrier.wait();
        let new = Arc::new(Engine::load_pack(&dir.path().join("new"))?);
        for (tx, _) in &readers {
            tx.send(new.clone())
                .map_err(|_| anyhow::anyhow!("reader failed"))?;
        }
        for (_, handle) in readers {
            handle.join().unwrap()?;
        }
        Ok(())
    })
}
