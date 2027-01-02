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
