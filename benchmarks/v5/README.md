# Frozen v0.4.0 controls

Build the four v4 examples and CLI from bc8384c0a1ce7f30050507223e869f3b015fc82c with Rust 1.95.0, --locked --release. Keep the binaries separate. Set RAYON_NUM_THREADS=4. The incremental example is an external driver copied unchanged to that checkout after freezing the original binaries. It does not change kernel sources. SHA-256 identifies each measured executable on this host.

Run the following from the corresponding checkout. Repeat for 1000000 facts. The first run records the reference and verifies answers. Fresh interleaved runs must use the same executables. A single pass is diagnostic only. Resource contention during build or capacity probes excludes a run from a speedup claim.

```sh
python3 -B benchmarks/v4_resident_baseline.py --binary target/release/examples/v4_resident_bench --facts 100000 --samples 20 --warmups 1 --threads 4 --output raw.json
python3 -B benchmarks/v5_compare.py raw.json
python3 -B benchmarks/v5_compare.py a1.json b1.json b2.json a2.json a3.json b3.json
target/release/examples/v5_incremental 100000
```

Measure separate v4_capacity processes at 1000000, 10000000, 30000000 and 100000000 with --readers 8 --rss-limit-mib 7000. Use --serial-reload at 100000000. A serial reload does not demonstrate overlapping reads. Run v4_estimate_quality both with default settings and with --correlation-skew.

The incremental driver changes one document by 10, 100, 1000 or 10000 facts. Each operation starts from the same mounted old snapshot. A replacement edits one input record. Both timers include saving the complete Pack. Verification compares the entire Pack byte stream and independently probes old and new asserted and derived views. The single copy rule makes every retraction relevant to all producers. Record full fallback separately.

## Additional probes

Use `--check-runtime --samples 1 --warmups 0` with the candidate resident driver via v4_resident_baseline.py. This independently checks the same queries after the unmetered samples. The exact cap is the observed work and serialized answer size. Repeat with work or output reduced by one and with zero deadline. The output check covers serialized bytes only. The v5 comparator refuses diagnostic runs.

Build the identical v5_mixed driver against each kernel. Run `python3 benchmarks/v5_mixed.py target/release/examples/v5_mixed 1000000` and repeat at 10M, 30M and 100M. The Linux process address space limit defaults to 6000 MiB. Each 1000 asserted quads includes 19 chain edges, 181 unique literals on a shared subject, 200 outgoing item links and 300 identical links in each of two named graphs. The independent expectations are 190 derived facts, 1190 physical quads, 300 matches for the default union versus 600 graph bindings per block, and 19 inferred successors of the first node. Save and serial reload are mandatory. The sampled answer checks include a negative asserted control. Timing for this extra workload is diagnostic.

## Reading the candidate evidence

Run `python3 -B benchmarks/v5_verdict.py` from the repository root to recompute the measured gates from these summaries. Exit 1 indicates unmet or missing evidence. A zero exit is insufficient for release without the separate semantic, proof and measurement review. In the diagnostic breakdown, point lookup and flat asserted count are basic reads. The other five frozen queries are evaluated as complex requests. The distinction is used only for this report.

The v5_mixed harness on this host uses the same Release libraries as the frozen and candidate binaries. The first candidate 30M mixed attempt was interrupted. The chain runs also preserve the first interrupted baseline separately. Full projection results for resident tests would contain every focus and are not stored here. The retained files contain corpus digests, identity, measurement summaries and the observed boundary checks.

## Cross-checks

Each additional 100K and 1M repeat uses the same six invocations and ABBAAB ordering after the large capacity jobs exit. Keep them separate as `compare100000-sequential.json` and `compare1000000-sequential.json`. Do not select the better of the two measurements. The candidate and reference resident binaries and the suite must be identical across repeats. The chain gate also compares both Pack inventory digests and lengths at each size.

For each binary directory, run the following in a fresh output directory with the candidate checkout as the working directory. Set `BIN` to the absolute directory holding the selected executables and `OUT` to the output directory.

```sh
"$BIN/v4_estimate_quality" > "$OUT/default.jsonl"
"$BIN/v4_estimate_quality" --correlation-skew > "$OUT/skew.jsonl"
python3 -B benchmarks/v4_estimate_orders.py "$BIN/ontokiln" "$OUT/orders" > "$OUT/orders-manifest.json"
"$BIN/v4_estimate_quality" --orders-pack "$OUT/orders/orders.pack" > "$OUT/orders.jsonl"
"$BIN/v4_estimate_quality" --wide-head > "$OUT/wide-head.jsonl"
"$BIN/v4_estimate_quality" --deep padded > "$OUT/padded.jsonl"
"$BIN/v4_estimate_quality" --deep mixed-width > "$OUT/mixed-width.jsonl"
python3 -B tests/benchmarks/test_v5_verdict.py
```

The last command exercises negative controls on temporary copies of the checked-in summaries. The verdict consumes those summaries, including the final per-matrix totals, and does not independently rerun Rust. A missing feasible witness is kept separate from a witnessed refusal. The order workload uses its own generated Pack and source digest.

Reproduce the extra failure diagnostic on Linux with
`RUST_BACKTRACE=full python3 -B benchmarks/v5_mixed.py "$BIN/v5_mixed" 100000000 --address-mib 6000`.
The stored diagnostic is a separate invocation. Only the application and vector-growth symbols are retained, without process addresses or build paths. The exact failing allocation may vary between runs, even with the same address space limit.
