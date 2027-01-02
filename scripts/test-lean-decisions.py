"""Reject changes to the Rust context surrounding the extracted decisions.

These edits must stop projection at the named structural check. They are not
counted as Lean counterexamples, which require successful projection.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "target/ast-edges/debug/ast-edges"
CONTROL = "crates/reasoner/src/v4/controlled.rs"
EVALUATOR = "vendor/spareval/src/eval.rs"
METER = "vendor/spareval/src/control.rs"
ORDER_POLL = "if control.step(Work::Poll).is_ok() {"
WITNESS = "crates/compiler/src/v4_materialize/witness.rs"
KERNEL = "crates/pack/src/v4/matching_kernel.rs"
PAGES = "vendor/spareval/src/rows.rs"
STREAM = "crates/pack/src/v4/stream.rs"
JOIN = "crates/compiler/src/v4_materialize/join.rs"
SATURATION_CONTROL = "crates/compiler/src/v4_materialize/saturation_control.rs"
INDEX = "crates/pack/src/v4/index_build.rs"
RECENT = "crates/compiler/src/v4/recent.rs"
SOURCE = "crates/compiler/src/v4.rs"
MATERIALIZE = "crates/compiler/src/v4_materialize.rs"
ARENA = "crates/compiler/src/v4_materialize/governed/budget.rs"
GOVERNED = "crates/compiler/src/v4_materialize/governed.rs"
REDUCTION = "crates/compiler/src/v4_materialize/governed/reduction.rs"
PREDICATE = "crates/compiler/src/v4_materialize/governed/predicate.rs"
BLOCKS = "crates/compiler/src/v4_materialize/governed/blocks.rs"
SAMPLE = "crates/compiler/src/v4_materialize/governed/sample.rs"
CASES = [
    (CONTROL, CONTROL + " Execution::charge_work", "budget.total_work.set(next)", "budget.total_work.set(amount)"),
    (CONTROL, "review Execution::charge", "self.charge_work(1)?", "self.charge_work(0)?"),
    (CONTROL, CONTROL + " Execution::write_output", "write(&mut output)?;", "let _ = write(&mut output);"),
    (KERNEL, f"{KERNEL} checked_rows",
     "end = matches.cursor;\n                return Some(Err(error));",
     "end = matches.end + 1;\n                return Some(Err(error));"),
    (CONTROL, "controlled query scan scope", "scope: Some(self),", "scope: None,"),
    (BLOCKS, f"{BLOCKS} Task::block_payload", "self.slots.iter().flatten().all(", "self.slots.iter().flatten().any("),
    (BLOCKS, f"{BLOCKS} Execution::finish_block", "high(n) as u32;", "low(n) as u32;"),
    (BLOCKS, f"{BLOCKS} decode", "u64::from(block[1])", "u64::from(block[0])"),
    (GOVERNED, f"{GOVERNED} Answer::grouped_rows", ".chunks_exact(self.width + 2)", ".chunks_exact(self.width + 1)"),
    (GOVERNED, f"{GOVERNED} Execution::derive",
     "if probe_pack_head(self.task.pack.term_count(), q) {",
     "if probe_pack_head(self.task.pack.quad_count(), q) {"),
    (GOVERNED, f"{GOVERNED} Execution::derive",
     "self.max_head = Some(pos);", "self.max_head = Some(index);"),
    (GOVERNED, f"{GOVERNED} Execution::probe_single_bucket",
     "return Ok((self.scan_head_tail(0, tail, q)?, runs));", "return Err(Stop::Work);"),
    (GOVERNED, f"{GOVERNED} common_head_prefix",
     "if graph == g && subject == s && predicate == p", "if subject == s && predicate == p"),
    (GOVERNED, f"{GOVERNED} Execution::derive",
     "if self.memory.can_charge(charge) {", "if true {"),
    (GOVERNED, f"{GOVERNED} could_feed",
     ".all(|(head, body)|", ".any(|(head, body)|"),
    (SAMPLE, f"{SAMPLE} Task::sample",
     "self.bind_sample(atom, rows.physical_at(0)?, &mut env)?;",
     "self.bind_sample(left, rows.physical_at(0)?, &mut env)?;"),
    (SAMPLE, f"{SAMPLE} merge_subjects",
     "if advance_left {\n            probe(a);",
     "probe(a);\n        if advance_left {"),
    (SAMPLE, f"{SAMPLE} overlap_with_hash",
     "let complete = left.try_for_each(|subject| {",
     "let complete = left.skip(1).try_for_each(|subject| {"),
    (GOVERNED, f"{GOVERNED} probe_pack_head",
     "probe_pack_head(terms: usize, [g, s, p, o]: Quad)",
     "probe_pack_head(terms: usize, [s, g, p, o]: Quad)"),
    ("crates/pack/src/v4.rs", "crates/pack/src/v4.rs PackV4::validate_with_terms",
     '(id as usize) < terms.len(), "invalid Pack v4 quad term ID"',
     '(id as usize) <= terms.len(), "invalid Pack v4 quad term ID"'),
    ("crates/pack/src/v4/validation.rs", "crates/pack/src/v4/validation.rs index",
     "    let mut previous = None;\n    for window in rows.chunks(VALIDATION_CHECK_ROWS) {",
     "    for window in rows.chunks(VALIDATION_CHECK_ROWS) {\n        let mut previous = None;"),
    ("src/engine/governed.rs", "src/engine/governed.rs grouped writer",
     "for _ in 0..count {", "for _ in 0..1 {"),
    (PREDICATE, f"{PREDICATE} Truth::negate", "yes: self.no,", "yes: self.yes,"),
    (KERNEL, f"{KERNEL} Matches::physical_at", "self.cursor + offset", "self.cursor + 0"),
    (GOVERNED, f"{GOVERNED} left_extent", "if needs_floor(incoming, joined)", "if needs_floor(joined, incoming)"),
    (REDUCTION, f"{REDUCTION} Execution::contains_key", "self.memory.usage.distinct_visits += 1;",
     "self.memory.usage.distinct_visits += 2;"),
    (ARENA, f"{ARENA} Memory::charge", "self.usage.work += amount;", "self.usage.work += 1;"),
    (ARENA, f"{ARENA} Memory::rewind", "self.cells.clear();", "self.cells.clear(); self.usage.work = 0;"),
    (GOVERNED, f"{GOVERNED} shares_single_pivot_key", "&& next[1..]", "&& next[0..]"),
    (GOVERNED, f"{GOVERNED} Execution::start", "skip: task.skip,", "skip: 0,"),
    (ARENA, f"{ARENA} Memory::check", "let bytes = words as u64 * 4;", "let bytes = words as u64 * 2;"),
    (ARENA, f"{ARENA} Memory::push", "self.check(row.len())?;", ""),
    (ARENA, f"{ARENA} Lease::drop", "fetch_sub(self.bytes,", "fetch_sub(0,"),
    (EVALUATOR, f"{EVALUATOR} HashJoinIterator::next", "probe.combine_with(&bucket[slot])",
     "probe.combine_with(&bucket[0])"),
    (EVALUATOR, f"{EVALUATOR} HashJoinIterator::next", "let mut remaining = resume.unwrap_or(bucket.len());",
     "let mut remaining = bucket.len();"),
    (EVALUATOR, f"{EVALUATOR} unconditional left join", "l == &Literal::from(true)",
     "l == &Literal::from(false)"),
    (CONTROL, f"{CONTROL} Execution::measure", "let plan = self.plan_rows.get();",
     "let plan = self.scanned.get();"),
    (CONTROL, f"{CONTROL} Execution::release", "self.buffered.set(live - n);",
     "self.buffered.set(0);"),
    (CONTROL, f"{CONTROL} Metered::execution_probe", "return scope.release(n).is_ok() && !stopped;",
     "return !stopped && scope.release(n).is_ok();"),
    (METER, f"{METER} Control::sort", "let hi = (mid + width).min(n);",
     "let hi = (mid + width).min(n - 1);"),
    (RECENT, f"{RECENT} storage", "bytes: [u8; 128]", "bytes: [u8; 256]"),
    (RECENT, f"{RECENT} Recent::resolve", "self.used = 0;", ""),
    (RECENT, f"{RECENT} Recent::resolve", "self.id = intern(terms, term)?;", "self.id = 0;"),
    (RECENT, f"{RECENT} Recent::resolve", "self.used = width as u8;", "self.used = 1;"),
    (RECENT, f"{RECENT} Recent::resolve", "return Ok(self.id);", "return Ok(0);"),
    ("src/engine/controlled.rs", "src/engine/controlled.rs build_in_scope",
     "        let built = publication::built(Ok(pack))?;\n        check()?;\n        Ok(built)",
     "        let built = publication::built(Ok(pack))?;\n        Ok(built)"),
    (SOURCE, f"{SOURCE} stopped preparation",
     "    if CHECKED {\n        check()?;\n    }\n    Ok(PreparedSources { parsed_sources })",
     "    Ok(PreparedSources { parsed_sources })"),
    (SOURCE, f"{SOURCE} source_statements_checked",
     "        let Reverse((quad, index, row)) = *head;",
     "        let Reverse((quad, index, _)) = *head;\n        let row = 0;"),
    (MATERIALIZE, f"{MATERIALIZE} SortedVocabulary::id",
     "u32::try_from(index).ok()", "u32::try_from(index + 1).ok()"),
    (SOURCE, f"{SOURCE} parse_snapshot", "predicates.resolve(&mut terms, predicate)?",
     "subjects.resolve(&mut terms, predicate)?"),
    (SOURCE, f"{SOURCE} parse_snapshot", "subjects.resolve(&mut terms, subject)?",
     "intern(&mut terms, subject)?"),
    (INDEX, f"{INDEX} index_windows", "check()?;\n            apply", "apply"),
    (INDEX, f"{INDEX} secondary",
     "if CHECKED {\n            check()?;\n        }\n        osp.par_sort",
     "osp.par_sort"),
    (INDEX, f"{INDEX} secondary", "cursors.fill(0);", ""),
    (INDEX, f"{INDEX} secondary", "            osp,\n            pos,\n            &mut cursors,",
     "            spo,\n            pos,\n            &mut cursors,"),
    (INDEX, f"{INDEX} radix_column", "            variation |= first ^ key;", "            variation ^= first ^ key;"),
    (INDEX, f"{INDEX} radix_column", "            std::mem::swap(&mut source, &mut target);", ""),
    (INDEX, f"{INDEX} radix_column", "scratch = allocate_cursors(distance + 1, check)?;",
     "scratch = allocate_cursors(input.len(), check)?;"),
    (INDEX, f"{INDEX} primary", "let next = position + 1;", "let next = position + 2;"),
    (INDEX, f"{INDEX} primary", "head = Reverse((key(quads[next], 0), next, end))",
     "head = Reverse((key(quads[next], 1), next, end))"),
    (INDEX, f"{INDEX} primary", "            osp,\n            pos,\n            Some(spo),",
     "            spo,\n            pos,\n            Some(osp),"),
    (INDEX, f"{INDEX} secondary", "        check()?;\n        radix_column(osp, pos, None,", "        radix_column(osp, pos, None,"),
    (INDEX, f"{INDEX} secondary", "vec![0u32; terms]", "vec![0u32; quads.len()]"),
    (INDEX, f"{INDEX} primary_counted", "let p = &mut predicates[quad[predicate] as usize];",
     "let p = &mut predicates[quad[subject] as usize];"),
    (INDEX, f"{INDEX} primary_counted", "copy_from_slice(&spo[terms + window.start..terms + window.end])",
     "copy_from_slice(&spo[window.clone()])"),
    (INDEX, f"{INDEX} distribute_counted", "output[*slot as usize] = id;", "output[0] = id;"),
    (INDEX, f"{INDEX} distribute_counted", "let size = *slot;", "let size = start;"),
    (JOIN, f"{JOIN} evaluate_pivot", "if active(body[pivot][2], delta)", "if true"),
    (JOIN, f"{JOIN} evaluate", "if compatible {", "if compatible && false {"),
    (SATURATION_CONTROL, f"{SATURATION_CONTROL} Checked::evaluate",
     "            undo(edits, env);\n            match outcome? {",
     "            match outcome? {"),
    ("crates/compiler/src/v4_materialize.rs", "rule seed allocation",
     "let mut selected = Vec::with_capacity(count);", "let mut selected = Vec::with_capacity(quads.len());"),
    (STREAM, f"{STREAM} publish", "    temp.send(Event::SyncFile)?;", ""),
    ("crates/pack/src/v4.rs", "crates/pack/src/v4.rs PendingFile::send",
     "Event::InstallNoReplace => {\n                poll_save(self.check)?;",
     "Event::InstallNoReplace => {"),
    (STREAM, f"{STREAM} write_body", "\n    out.drain();", ""),
    (STREAM, f"{STREAM} write_body", "out.ids(&pack.spo);\n    out.ids(&pack.pos);",
     "out.ids(&pack.pos);\n    out.ids(&pack.spo);"),
    (STREAM, f"{STREAM} decode", "let spo = reader.ids(q)?;\n        let pos = reader.ids(q)?;",
     "let pos = reader.ids(q)?;\n        let spo = reader.ids(q)?;"),
    (STREAM, f"{STREAM} decode", "BufReader::with_capacity(WINDOW - READ_BATCH, source)",
     "BufReader::with_capacity(WINDOW, source)"),
    ("src/query.rs", "src/query.rs expose_bindings",
     "many_names && index.is_none()", "index.is_none()"),
    ("src/shacl.rs", "src/shacl.rs SchemaCache::get_or_compile",
     "let mut cached = Self::lock(&slot, scope)?;", "let mut cached = Self::lock(&slot, None)?;"),
    ("src/shacl/native_meter.rs", "src/shacl/native_meter.rs NativeMeter::evaluate",
     "work.checked_add(values.len().max(1))", "work.checked_add(1)"),
    (STREAM, f"{STREAM} Decoder::dictionary", "self.bytes(end - start)?",
     "self.bytes(end - start - 1)?"),
    ("src/artifact.rs", "src/artifact.rs load_pack",
     "PackFormat::same_metadata(&actual, &manifest.metadata)", "true"),
    (STREAM, f"{STREAM} decode", "checked.digest.as_ref() == Some(&digest)", "true"),
    (STREAM, f"{STREAM} HashRead::read", "        self.full.update(&output[..n]);", ""),
    (STREAM, f"{STREAM} decode", "check_body(checked.digest.is_some())", "false"),
    ("crates/compiler/src/v4.rs", "source rows and index", "order.reverse();", ""),
    ("crates/compiler/src/v4.rs", "source rows and index", "order.shrink_to_fit();", ""),
    ("crates/pack/src/v4.rs", "source rows and index", "let mut osp = spo.clone();",
     "let mut osp = spo.clone().clone();"),
    (STREAM, f"{STREAM} verify", "    hash.update(counts);", ""),
    (STREAM, f"{STREAM} Decoder::check", "wire_layout::matches_body_size(t, q, r, d, m, self.size)",
     "wire_layout::matches_body_size(t, q, r, m, d, self.size)"),
    (KERNEL, f"{KERNEL} partition", "size -= half;", "let _ = probe(quads, permutation, mid, bound, order, inclusive); size -= half;"),
    (KERNEL, f"{KERNEL} range", "(0, permutation.len())", "(0, 0)"),
    (PAGES, f"{PAGES} Rows::push", "std::mem::take(&mut self.flat)", "std::mem::replace(&mut self.flat, Vec::with_capacity(PAGE))"),
    (CONTROL, f"{CONTROL} Execution::run_request", "scan_rows: scope.scanned.get(),", "scan_rows: 0,"),
    (CONTROL, "Execution::collect", "writer.serialize(&row)?;", "let _ = row;"),
    (EVALUATOR, "operation, charge and release sites", ORDER_POLL, "if true {"),
    (EVALUATOR, "ORDER BY deferred error guard", ORDER_POLL, "if control.step(Work::Poll).is_err() {"),
    (EVALUATOR, "operation, charge and release sites", "control.step(Work::Poll).ok()?;", ""),
    (EVALUATOR, "operation, charge and release sites", ".and_then(|()| control.step(Work::Poll))", ""),
    (METER, f"{METER} Control::sort", "if offset % 1024 == 0 {", "if offset % 2048 == 0 {"),
    (METER, f"{METER} Control::sort", "tmp[order[dest]] = dest;", "tmp[dest] = order[dest];"),
    (WITNESS, "Explainer::verify", "validate_target(target)?;\n        if proof.snapshot",
     "if proof.steps.is_empty() { return Ok(()); }\n        validate_target(target)?;\n        if proof.snapshot"),
    (WITNESS, "Explainer::new", 'let original = profile == "no-rules-v1"',
     'let original = true || profile == "no-rules-v1"'),
    ("src/scenario.rs", "scenario::worlds", "vec![known]", "values"),
    ("src/scenario.rs", "scenario::summarize", '"min":min,"max":max', '"min":max,"max":min'),
    ("src/diff.rs", "diff::bag", "for (key, count) in counts {",
     "for (key, count) in counts.into_iter().take(limit) {"),
]


def check(root):
    def project():
        return subprocess.run([BINARY, "decisions"], cwd=root, capture_output=True, text=True)

    baseline = project()
    if baseline.returncode:
        raise RuntimeError(f"Baseline projection failed\n{baseline.stderr}")
    for filename, context, old, new in CASES:
        path = root / filename
        original = path.read_text()
        if original.count(old) != 1:
            raise ValueError(f"{context} requires a unique mutation site")
        try:
            path.write_text(original.replace(old, new))
            result = project()
            if not result.returncode or f"failed: review {context}" not in result.stderr:
                raise RuntimeError(f"{context} missed or unrelated failure\n{result.stderr[:300]}")
        finally:
            path.write_text(original)
    restored = project()
    restored.check_returncode()
    if baseline.stdout != restored.stdout:
        raise RuntimeError("Restored projection changed")
    print(f"Rejected {len(CASES)} structural changes and restored the original projection.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for folder in ("src", "crates", "vendor"):
            shutil.copytree(ROOT / folder, Path(tmp) / folder)
        check(Path(tmp))
