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
