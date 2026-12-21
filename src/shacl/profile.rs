//! Synchronous, opt-in validation timings. Nothing is stored on the shared Engine.
use serde_json::{Value, json};
use std::{
    cell::Cell,
    time::{Duration, Instant},
};

#[derive(Clone, Copy, Default)]
struct Timings {
    full_native: Duration,
    full_builds: usize,
    report_start: Option<Instant>,
}

thread_local! {
    static CURRENT: Cell<Option<Timings>> = const { Cell::new(None) };
}

/// Measure one synchronous validation on this thread, including any provenance.
/// The native timer is specific to full Rudof graph construction. Evaluation
/// includes shape preparation, local projections and any SPARQL data conversion.
pub fn measure<T>(run: impl FnOnce() -> T) -> (T, Value) {
    struct Restore(Option<Timings>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CURRENT.set(self.0);
        }
    }
    let _restore = Restore(CURRENT.replace(Some(Timings::default())));
    let start = Instant::now();
    let result = run();
    let end = Instant::now();
    let times = CURRENT.get().unwrap();
    let report = times.report_start.unwrap_or(end);
    let ms = |d: Duration| d.as_secs_f64() * 1000.;
    (
        result,
        json!({
            "native_graph_builds": times.full_builds,
            "native_graph_ms": ms(times.full_native),
            "evaluation_ms": ms((report-start).saturating_sub(times.full_native)),
            "report_ms": ms(end-report)
        }),
    )
}

pub(super) fn begin_report() {
    if let Some(mut times) = CURRENT.get() {
        times.report_start = Some(Instant::now());
        CURRENT.set(Some(times));
    }
}

pub(super) struct NativeBuild(Option<Instant>);
pub(super) fn native_build() -> NativeBuild {
    NativeBuild(CURRENT.get().map(|_| Instant::now()))
}
impl Drop for NativeBuild {
    fn drop(&mut self) {
        if let (Some(start), Some(mut times)) = (self.0, CURRENT.get()) {
            times.full_native += start.elapsed();
            times.full_builds += 1;
            CURRENT.set(Some(times));
        }
    }
}
