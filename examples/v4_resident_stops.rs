//! Run each stop mode in a separate reader. Never install this allocator in the library.
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::{
    OntologyEngine,
    controlled::{self, Options, Status},
};
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    fs,
    path::PathBuf,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
    thread,
};

#[derive(Parser)]
struct Args {
    #[arg(long)]
    pack: PathBuf,
    /// A SELECT that visits more than the requested number of rows.
    #[arg(long)]
    query: PathBuf,
    /// An independent ASK with a known true answer on this Pack.
    #[arg(long)]
    check: PathBuf,
    #[arg(
        long,
        conflicts_with = "cancel_bytes",
        required_unless_present = "cancel_bytes"
    )]
    scan_rows: Option<u64>,
    /// Cancel from another thread after this increase in live Rust allocation.
    #[arg(long)]
    cancel_bytes: Option<usize>,
    #[arg(long, default_value_t = 40)]
    rounds: usize,
    #[arg(long, default_value_t = 5)]
    warmups: usize,
    #[arg(long)]
    analyze: bool,
    /// Diagnostic only. Ask glibc to return free pages once, after all samples.
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[arg(long)]
    trim_at_end: bool,
}

struct Counting;
#[global_allocator]
static ALLOCATOR: Counting = Counting;
static PEAK: AtomicUsize = AtomicUsize::new(0);
static LIVE: AtomicUsize = AtomicUsize::new(0);

// SAFETY: every pointer and layout is passed through unchanged to System.
// The counters never allocate or call into application code.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            let before = LIVE.fetch_add(layout.size(), Relaxed);
            PEAK.fetch_max(before + layout.size(), Relaxed);
        }
        ptr
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        unsafe { System.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let new = unsafe { System.realloc(ptr, layout, size) };
        if !new.is_null() {
            let before = LIVE.fetch_add(size.wrapping_sub(layout.size()), Relaxed);
            PEAK.fetch_max(before - layout.size() + size, Relaxed);
        }
        new
    }
}

fn rss_kib() -> Option<usize> {
    fs::read_to_string("/proc/self/status")
        .ok()?
        .lines()
        .find_map(|line| {
            line.strip_prefix("VmRSS:")?
                .split_whitespace()
                .next()?
                .parse()
                .ok()
        })
}

fn main() -> Result<()> {
    let args = Args::parse();
    let engine = OntologyEngine::load_pack(&args.pack)?;
    let query = fs::read_to_string(&args.query)?;
    let check = fs::read_to_string(&args.check)?;
    let verify = || -> Result<()> {
        let reply = controlled::query(&engine, &check, View::Closure, &Options::default());
        ensure!(reply.report.status == Status::Complete, "probe failed");
        let answer: Value = serde_json::from_slice(&reply.answer.unwrap())?;
        ensure!(answer["boolean"] == true, "expected true ASK");
        Ok(())
    };
    verify()?;
    let mut baseline = None;
    let loaded_rss = rss_kib();
    // Initialize stdout before measuring the steady-state allocation.
    let _out = std::io::stdout();
    ensure!(
        args.rounds > 0 && args.scan_rows != Some(0) && args.cancel_bytes != Some(0),
        "require positive load and rounds"
    );
    let rounds = args
        .warmups
        .checked_add(args.rounds)
        .ok_or_else(|| anyhow::anyhow!("too many rounds"))?;
    for round in 0..rounds {
        let start = LIVE.load(Relaxed);
        PEAK.store(start, Relaxed);
        let scanned = {
            let options = Options {
                max_scan_rows: args.scan_rows,
                analyze: args.analyze,
                ..Options::default()
            };
            let run = || controlled::query(&engine, &query, View::Closure, &options);
            let reply = if let Some(delta) = args.cancel_bytes {
                struct Finish<'a>(&'a AtomicBool);
                impl Drop for Finish<'_> {
                    fn drop(&mut self) {
                        self.0.store(true, Relaxed);
                    }
                }
                let done = AtomicBool::new(false);
                let token = options.cancellation.clone();
                let limit = LIVE
                    .load(Relaxed)
                    .checked_add(delta)
                    .ok_or_else(|| anyhow::anyhow!("cancel threshold overflow"))?;
                thread::scope(|s| {
                    s.spawn(|| {
                        while !done.load(Relaxed) {
                            if LIVE.load(Relaxed) >= limit {
                                token.cancel();
                                break;
                            }
                            thread::yield_now();
                        }
                    });
                    // Stop the watcher even when the evaluator unwinds.
                    let _finish = Finish(&done);
                    run()
                })
            } else {
                run()
            };
            let expected = if args.cancel_bytes.is_some() {
                Status::Cancelled
            } else {
                Status::ScanBudgetExceeded
            };
            ensure!(
                reply.report.status == expected
                    && reply.answer.is_none()
                    && reply.report.scan_rows > 0,
                "expected a mid-scan stop: {:?}",
                reply.report
            );
            reply.report.scan_rows
        };
        let peak = PEAK.load(Relaxed);
        let live = LIVE.load(Relaxed);
        let rss = rss_kib();
        verify()?;
        if round >= args.warmups {
            let first = *baseline.get_or_insert(live);
            println!(
                "{}",
                json!({"round":round-args.warmups+1, "scan_rows":scanned,
                "loaded_rss_kib":loaded_rss, "live_bytes":live, "peak_extra_bytes":peak.saturating_sub(start), "rss_kib":rss, "live_delta": live as i64 - first as i64})
            );
        }
    }
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    if args.trim_at_end {
        unsafe extern "C" {
            fn malloc_trim(pad: usize) -> std::ffi::c_int;
        }
        // SAFETY: glibc takes a byte count, no caller-owned pointers.
        // Process-wide, so only used in this standalone probe after sampling.
        let before = rss_kib();
        unsafe {
            malloc_trim(0);
        }
        let after = rss_kib();
        eprintln!(
            "{}",
            json!({"before_trim_kib":before, "after_trim_kib":after})
        );
    }
    Ok(())
}
