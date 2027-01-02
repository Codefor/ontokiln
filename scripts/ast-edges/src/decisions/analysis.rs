use super::*;

fn output(file: &str) {
    let b = body(file, "OutputBuffer::write");
    let sites = Sites::new(&b);
    let rejected = sites.condition(parse_quote!({
        self.scope.check()?;
        return Err(self.scope.halt(Status::OutputBudgetExceeded));
    }));
    emit(
        "rejectOutput (held chunk limit : Nat)",
        rejected,
        &[
            (parse_quote!(self.bytes.len()), "held"),
            (parse_quote!(data.len()), "chunk"),
            (parse_quote!(limit), "limit"),
        ],
    );
    let offset = sites.local("offset");
    emit(
        "outputOffset (held window : Nat) : Nat",
        offset,
        &[
            (parse_quote!(self.bytes.len()), "held"),
            (parse_quote!(OUTPUT_WINDOW), "window"),
        ],
    );
    let window = unique(
        syn::parse_file(&std::fs::read_to_string(file).unwrap())
            .unwrap()
            .items
            .into_iter()
            .filter_map(|i| match i {
                syn::Item::Const(c) if c.ident == "OUTPUT_WINDOW" => Some(*c.expr),
                _ => None,
            }),
        "output window",
    );
    emit("outputWindow : Nat", &window, &[]);
    assert_eq!(
        b,
        parse_quote!({
            let offset = #offset;
            if offset == 0 {
                self.scope.check()?;
            }
            let len = data.len().min(OUTPUT_WINDOW - offset);
            if let Some(limit) = self.scope.options.max_output_bytes {
                if #rejected {
                    self.scope.check()?;
                    return Err(self.scope.halt(Status::OutputBudgetExceeded));
                }
                let needed = self.bytes.len() + len;
                if needed > self.bytes.capacity() {
                    self.scope.check()?;
                    let target = self.bytes.capacity().saturating_mul(2).max(OUTPUT_WINDOW).max(needed).min(limit);
                    self.bytes.try_reserve_exact(target - self.bytes.len()).map_err(io::Error::other)?;
                }
            }
            self.bytes.extend_from_slice(&data[..len]);
            Ok(len)
        }),
        "review OutputBuffer::write"
    );
    fixed(
        file,
        "Execution::encode_json",
        "{ self.write_output(|out| { serde_json::to_writer(out, report)?; Ok(()) }) }",
    );
    fixed(
        file,
        "Execution::write_output",
        "{
        self.check()?;
        let mut output = OutputBuffer { scope: self, bytes: Vec::new(), };
        write(&mut output)?;
        self.check()?;
        Ok(output.bytes)
    }",
    );
}

pub(super) fn extract() {
    let file = "crates/reasoner/src/v4/controlled.rs";
    let b = body(file, "Execution::charge");
    let s = Sites::new(&b);
    let over = s.lambda(parse_quote!(limit), "is_some_and");
    let inc = unique(
        s.exprs.iter().filter_map(|e| match e {
            Expr::MethodCall(m) if m.method == "saturating_add" => Some(&m.args[0]),
            _ => None,
        }),
        "work increment",
    );
    emit("increment : Nat", inc, &[]);
    emit(
        "overBudget (used limit : Nat)",
        over,
        &[(parse_quote!(n), "used"), (parse_quote!(max), "limit")],
    );
    assert_eq!(
        b,
        parse_quote!({
            let n = used.get();
            if limit.is_some_and(|max| #over) {
                return Err(self.halt(reason));
            }
            if reason != Status::BufferBudgetExceeded {
                self.charge_work(1)?;
            }
            used.set(n.saturating_add(#inc));
            Ok(())
        }),
        "review Execution::charge"
    );
    let b = body(file, "Execution::collect");
    let s = Sites::new(&b);
    let over = s.lambda(parse_quote!(self.options.max_rows), "is_some_and");
    emit(
        "overRows (used limit : Nat)",
        over,
        &[(parse_quote!(n), "used"), (parse_quote!(cap), "limit")],
    );
    let index = unique(
        s.exprs.iter().filter_map(|expr| match expr {
            Expr::MethodCall(call)
                if call.method == "get" && *call.receiver == parse_quote!(row) =>
            {
                Some(&call.args[0])
            }
            _ => None,
        }),
        "public result slot",
    );
    emit(
        "publicSlotIndex (index : Nat) : Nat",
        index,
        &[(parse_quote!(index), "index")],
    );
    assert_eq!(
        b,
        parse_quote!({
            self.write_output(|out| {
            let serializer = QueryResultsSerializer::from_format(QueryResultsFormat::Json);
            match results {
                QueryResults::Boolean(value) => {
                    serializer.serialize_boolean_to_writer(out, value)?;
                }
                QueryResults::Solutions(rows) => {
                    let variables = columns.unwrap_or_else(|| rows.variables());
                    let slots = columns.map(|columns| {
                        let keep: BTreeSet<_> = columns.iter().collect();
                        rows.variables()
                            .iter()
                            .map(|variable| keep.contains(variable).then(|| variable.clone()))
                            .collect::<Vec<_>>()
                    });
                    let mut writer = serializer.serialize_solutions_to_writer(out, variables.to_vec())?;
                    for row in rows {
                        self.check()?;
                        let row = row?;
                        let n = self.solutions.get();
                        if self.options.max_rows.is_some_and(|cap| #over) {
                            if !self.options.allow_truncation {
                                return Err(self.halt(Status::ResultBudgetExceeded).into());
                            }
                            self.truncated.set(true);
                            break;
                        }
                        if let Some(slots) = &slots {
                            writer.serialize(slots.iter().enumerate().filter_map(
                                |(index, variable)| variable.as_ref().zip(row.get(#index)),
                            ))?;
                        } else {
                            writer.serialize(&row)?;
                        }
                        self.solutions.set(n.saturating_add(1));
                    }
                    writer.finish()?;
                }
                QueryResults::Graph(_) => anyhow::bail!("expected SELECT or ASK"),
            }
                Ok(())
            })
        }),
        "review Execution::collect"
    );
    println!(
        "def publicSlots (keep : Nat → Bool) (columns : List Nat) :=
  columns.map (fun column => if keep column then some column else none)"
    );
    output(file);
    stages(file);
    fixed(
        file,
        "Execution::run",
        r#"{
        Self::run_request(options, None, work).response
    }"#,
    );
    fixed(
        file,
        "Execution::run_with_limits",
        r#"{
        Self::run_request(&options.execution, Some(options), work)
    }"#,
    );
    let b = body(file, "Execution::run_request");
    let sites = Sites::new(&b);
    let outstanding = sites.condition(parse_quote!({
        let _ = scope.halt(Status::Failed);
    }));
    emit(
        "outstanding (live : Nat)",
        outstanding,
        &[(parse_quote!(scope.buffered.get()), "live")],
    );
    assert_eq!(
        b,
        parse_quote!({
            let scope = Self {
                options,
                runtime: runtime.map(RuntimeBudget::new),
                start: Instant::now(),
                stop: Cell::new(None),
                requests: Cell::new(0),
                scanned: Cell::new(0),
                plan_rows: Cell::new(0),
                join_candidates: Cell::new(0),
                path_steps: Cell::new(0),
                sort_comparisons: Cell::new(0),
                buffered: Cell::new(0),
                peak_buffered: Cell::new(0),
                solutions: Cell::new(0),
                truncated: Cell::new(false),
                explanation: Cell::new(None),
            };
            let result = scope
                .check()
                .map_err(anyhow::Error::from)
                .and_then(|()| work(&scope));
            let _ = scope.check();
            if #outstanding {
                let _ = scope.halt(Status::Failed);
            }
            if let Some(budget) = &scope.runtime
                && budget.concat_bytes.get() != 0
            {
                drop(scope.halt(Status::Failed));
            }
            let (status, answer, error) = match (scope.stop.get(), result) {
                (Some(Status::Failed), _) if scope.runtime.as_ref().is_some_and(|b| b.work_stopped.get()) =>
                    { (Status::Failed, None, Some("TOTAL_WORK_EXCEEDED".to_owned())) }
                (Some(reason), _) => (reason, None, None),
                (None, Err(e)) => (Status::Failed, None, Some(format!("{e:#}"))),
                (None, Ok(bytes)) => (
                    if scope.truncated.get() {
                        Status::Truncated
                    } else {
                        Status::Complete
                    },
                    Some(bytes),
                    None,
                ),
            };
            let response = Response {
                answer,
                report: Report {
                    status,
                    elapsed_ms: scope.start.elapsed().as_secs_f64() * 1000.,
                    scan_requests: scope.requests.get(),
                    scan_rows: scope.scanned.get(),
                    plan_rows: scope.plan_rows.get(),
                    join_candidates: scope.join_candidates.get(),
                    path_steps: scope.path_steps.get(),
                    sort_comparisons: scope.sort_comparisons.get(),
                    peak_buffered_rows: scope.peak_buffered.get(),
                    solution_rows: scope.solutions.get(),
                    explanation: scope.explanation.take(),
                    error,
                },
            };
            RuntimeResponse {
                response,
                runtime: scope.runtime.map_or_else(RuntimeReport::default, RuntimeBudget::report),
            }
        }),
        "review {file} Execution::run_request"
    );
    println!(
        "def deliver {{α : Type}} (stopped : Bool) (result : Option α) : Option α :=
  if stopped then none else result"
    );
    witness();
    scenario();
    incremental();
    diff();
}

// Each delta is translated with its own two legal operands. In particular a
// snapshot of a different counter must fail even if both happen to be zero.
fn stages(file: &str) {
    let b = body(file, "Execution::measure");
    let sites = Sites::new(&b);
    let metrics = unique(
        sites.exprs.iter().filter_map(|e| match e {
            Expr::Struct(st) if st.path.is_ident("StageMetrics") => Some(st),
            _ => None,
        }),
        "stage metrics",
    );
    let field = |name: &str| {
        unique(
            metrics.fields.iter().filter_map(|f| match &f.member {
                syn::Member::Named(id) if id == name => Some(&f.expr),
                _ => None,
            }),
            name,
        )
    };
    let requests = field("scan_requests");
    let scans = field("scan_rows");
    let plan = field("plan_rows");
    let joins = field("join_candidates");
    let paths = field("path_steps");
    let sorts = field("sort_comparisons");
    assert_eq!(
        b,
        parse_quote!({
            let start = Instant::now();
            let requests = self.requests.get();
            let scanned = self.scanned.get();
            let plan = self.plan_rows.get();
            let joins = self.join_candidates.get();
            let paths = self.path_steps.get();
            let sorts = self.sort_comparisons.get();
            let result = self.check().map_err(anyhow::Error::from).and_then(|()| work());
            let result = self.check().map_err(anyhow::Error::from).and(result);
            (
                result,
                StageMetrics {
                    elapsed_ms: start.elapsed().as_secs_f64() * 1000.,
                    scan_requests: #requests,
                    scan_rows: #scans,
                    plan_rows: #plan,
                    join_candidates: #joins,
                    path_steps: #paths,
                    sort_comparisons: #sorts,
                    explanation: self.explanation.take(),
                },
            )
        }),
        "review {file} Execution::measure"
    );
    for (name, expr, current, prior) in [
        (
            "requests",
            requests,
            parse_quote!(self.requests.get()),
            parse_quote!(requests),
        ),
        (
            "scans",
            scans,
            parse_quote!(self.scanned.get()),
            parse_quote!(scanned),
        ),
        (
            "plan",
            plan,
            parse_quote!(self.plan_rows.get()),
            parse_quote!(plan),
        ),
        (
            "joins",
            joins,
            parse_quote!(self.join_candidates.get()),
            parse_quote!(joins),
        ),
        (
            "paths",
            paths,
            parse_quote!(self.path_steps.get()),
            parse_quote!(paths),
        ),
        (
            "sorts",
            sorts,
            parse_quote!(self.sort_comparisons.get()),
            parse_quote!(sorts),
        ),
    ] {
        emit(
            &format!("{name}Delta (after prior : Nat)"),
            expr,
            &[(current, "after"), (prior, "prior")],
        );
    }
}

fn witness() {
    let b = body(
        "crates/compiler/src/v4_materialize/witness.rs",
        "Explainer::verify",
    );
    let s = Sites::new(&b);
    emit(
        "exhausted (steps cap : Nat)",
        s.condition(parse_quote!({
            return Err(Error::Exhausted);
        })),
        &[
            (parse_quote!(proof.steps.len()), "steps"),
            (parse_quote!(max_steps), "cap"),
        ],
    );
    s.sequence(parse_quote!({
        for &index in refs {
            premises.push(*rows.get(index).ok_or(Error::InvalidProof)?);
            used[index] = true;
        }
        if entry.instantiate(self.pack, quad, &premises)? != *bindings {
            return Err(Error::InvalidProof);
        }
    }));
    let Expr::Block(block) = s.lambda(parse_quote!(ids.iter()), "any") else {
        panic!()
    };
    emit(
        "source (doc sha requested expected : String)",
        tail(&block.block),
        &[
            (parse_quote!(d.document_id), "doc"),
            (parse_quote!(d.sha256), "sha"),
            (parse_quote!(*document_id), "requested"),
            (parse_quote!(*sha256), "expected"),
        ],
    );
    let [.., Stmt::Expr(Expr::If(last), None), Stmt::Expr(_, None)] = &*b.stmts else {
        panic!()
    };
    assert_eq!(
        last.then_branch,
        parse_quote!({
            return Err(Error::InvalidProof);
        })
    );
    let Expr::MethodCall(call) = &*last.cond else {
        panic!()
    };
    assert!(
        call.method == "contains" && call.args.len() == 1 && call.args[0] == parse_quote!(&false)
    );
    let Expr::Index(idx) = &*call.receiver else {
        panic!()
    };
    let Expr::Range(range) = &*idx.index else {
        panic!()
    };
    assert!(
        *idx.expr == parse_quote!(used)
            && range.start.is_none()
            && matches!(range.limits, syn::RangeLimits::HalfOpen(_))
    );
    let end = term(
        range.end.as_ref().unwrap(),
        &[(parse_quote!(used.len()), "n")],
    );
    println!(
        "def allUsed (n : Nat) (used : List Nat) :=
  !((List.range {end}).any (fun i => decide (i ∉ used)))"
    );
}

fn scenario() {
    let file = "src/scenario.rs";
    let b = body(file, "worlds");
    let s = Sites::new(&b);
    emit(
        "worldBudget (previous choices cap : Nat)",
        s.ensure("scenario world limit exceeded"),
        &[
            (parse_quote!(result.len()), "previous"),
            (parse_quote!(limit.min(4096)), "min cap 4096"),
            (parse_quote!(allowed.len()), "choices"),
        ],
    );
    s.sequence(parse_quote!({
        let mut next = Vec::new();
        for previous in result {
            for value in &allowed {
                let mut complete = previous.clone();
                complete.insert(name.clone(), value.clone());
                next.push(complete);
            }
        }
        result = next;
    }));
    let b = body(file, "summarize");
    let s = Sites::new(&b);
    let Expr::If(m) = s.local("min") else {
        panic!()
    };
    let Expr::Block(other) = &*m.else_branch.as_ref().unwrap().1 else {
        panic!()
    };
    assert_eq!(m.then_branch, parse_quote!({ min }));
    assert_eq!(other.block, parse_quote!({ 0 }));
    emit(
        "everyWorld (seen worlds : Nat)",
        &m.cond,
        &[
            (parse_quote!(seen), "seen"),
            (parse_quote!(bags.len()), "worlds"),
        ],
    );
    let b = body(file, "evaluate");
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        ensure!(
            report.status == Status::Complete,
            "world {}: {:?} {:?}",
            i + 1,
            report.status,
            report.error
        );
        charge(&mut options.max_rows, report.solution_rows)?;
        charge(&mut options.max_scan_rows, report.scan_rows)?;
        charge(&mut options.max_plan_rows, report.plan_rows)?;
        charge(&mut options.max_path_steps, report.path_steps)?;
        charge(&mut options.max_join_candidates, report.join_candidates)?;
        charge(&mut options.max_sort_comparisons, report.sort_comparisons)?;
        let answer: Value = serde_json::from_slice(&response.answer.context("missing answer")?)?;
        bags.push(bag(&answer)?);
    }));
    assert_eq!(
        body(file, "charge"),
        parse_quote!({
            if let Some(left) = limit {
                *left = left
                    .checked_sub(count)
                    .context("scenario budget exceeded")?;
            }
            Ok(())
        })
    );
    println!(
        "def charge (left count : Nat) : Option Nat := if count ≤ left then some (left-count) else none"
    );
    assert_eq!(
        body(file, "verify"),
        parse_quote!({
            let mut actual = evaluate(engine, request, view, limits)?;
            let mut saved = previous.clone();
            for report in [&mut actual, &mut saved] {
                report
                    .as_object_mut()
                    .context("invalid scenario report")?
                    .remove("metrics");
            }
            ensure!(actual == saved, "scenario replay mismatch");
            Ok(())
        })
    );
}

fn incremental() {
    let b = body("crates/compiler/src/v4/reuse.rs", "prepare");
    let s = Sites::new(&b);
    emit(
        "reuse (id fmt digest : String) (base : Option String) (id' fmt' digest' : String) (base' : Option String)",
        s.lambda(parse_quote!(documents.get(i)), "is_some_and"),
        &[
            (parse_quote!(d.document_id), "id"),
            (parse_quote!(d.format), "fmt"),
            (parse_quote!(d.sha256), "digest"),
            (parse_quote!(d.base_iri), "base"),
            (parse_quote!(s.document_id), "id'"),
            (parse_quote!(s.format), "fmt'"),
            (parse_quote!(s.expected_sha256), "digest'"),
            (parse_quote!(s.base_iri), "base'"),
        ],
    );
    emit(
        "fresh (actual expected : String)",
        s.ensure("RDF source SHA-256 mismatch: {}"),
        &[
            (parse_quote!(format!("{:x}", digest.finalize())), "actual"),
            (parse_quote!(source.expected_sha256), "expected"),
        ],
    );
    let file = "crates/compiler/src/v4_materialize/incremental.rs";
    let b = body(file, "attempt");
    let s = Sites::new(&b);
    emit(
        "recipeChanged (current old : String)",
        s.condition(parse_quote!({
            report.mode = Mode::FullAfterRecipeChange;
            report.rederived_rules = program.len();
            return Ok(None);
        })),
        &[
            (parse_quote!(format!("{fingerprint:x}")), "current"),
            (parse_quote!(meta.semantic_fingerprint), "old"),
        ],
    );
    emit(
        "recompute (removed : Nat)",
        s.condition(parse_quote!({
            return rederive(changes, report, program, kind, quads);
        })),
        &[(
            parse_quote!(changes.removed_predicates.is_empty()),
            "decide (removed = 0)",
        )],
    );
    let b = body(file, "rederive");
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        let mut affected = changes.removed_predicates;
        affected.extend(changes.promoted_predicates);
        affected.extend(changes.added.into_iter().map(|q| q[2]));
        loop {
            let before = affected.len();
            for rule in program {
                let Cell::Fixed(head) = rule.head[2] else {
                    return Ok(None);
                };
                if rule.body.iter().any(|atom| match atom[2] {
                    Cell::Var(_) => true,
                    Cell::Fixed(id) => affected.contains(&id),
                }) {
                    affected.insert(head);
                }
            }
            if before == affected.len() {
                break;
            }
        }
    }));
    emit(
        "keep (affected : Bool)",
        s.lambda(parse_quote!(retained), "retain"),
        &[(parse_quote!(affected.contains(&q[2])), "affected")],
    );
    emit(
        "active (affected : Bool)",
        s.lambda(parse_quote!(program.iter()), "filter"),
        &[(
            parse_quote!(matches!(rule.head[2],Cell::Fixed(p) if affected.contains(&p))),
            "affected",
        )],
    );
}

fn diff() {
    let b = body("src/diff.rs", "bag");
    let s = Sites::new(&b);
    let Stmt::Expr(Expr::ForLoop(f), None) = &b.stmts[1] else {
        panic!()
    };
    let Expr::Array(sides) = &*f.expr else {
        panic!()
    };
    assert_eq!(sides.elems.len(), 2);
    let mut weights = Vec::new();
    for (pair, side) in sides
        .elems
        .iter()
        .zip([parse_quote!(a), parse_quote!(b)] as [Expr; 2])
    {
        let Expr::Tuple(t) = pair else { panic!() };
        assert!(t.elems.len() == 2 && t.elems[0] == side);
        weights.push(term(&t.elems[1], &[(parse_quote!(-1), "-1")]));
    }
    println!(
        "def balance (before after : Nat) : Int := (before : Int) * ({}) + (after : Int) * ({})",
        weights[0], weights[1]
    );
    let Expr::If(branch) = s.local("output") else {
        panic!()
    };
    assert_eq!(
        b,
        parse_quote!({
            let mut counts = BTreeMap::<String, isize>::new();
            for (rows, sign) in #sides {
                for row in rows {
                    let mut normalized = row.clone();
                    normalized.sort_all_objects();
                    *counts
                        .entry(serde_json::to_string(&normalized)?)
                        .or_default() += sign;
                }
            }
            let mut delta = Delta::default();
            for (key, count) in counts {
                let output = #branch;
                let n = count.unsigned_abs();
                output.count += n;
                let take = n.min(limit.saturating_sub(output.samples.len()));
                if take > 0 {
                    let row: Value = serde_json::from_str(&key)?;
                    output.samples.extend(std::iter::repeat_n(row, take));
                }
            }
            Ok(delta)
        }),
        "review diff::bag"
    );
    // The sign alone does not say which bucket receives the delta.
    let condition = &branch.cond;
    let removed: Expr = if *branch
        == parse_quote!(if #condition {
            &mut delta.removed
        } else {
            &mut delta.added
        }) {
        *condition.clone()
    } else {
        assert_eq!(
            *branch,
            parse_quote!(if #condition {
                &mut delta.added
            } else {
                &mut delta.removed
            }),
            "review diff::bag destinations"
        );
        parse_quote!(!(#condition))
    };
    emit(
        "removed (count : Int)",
        &removed,
        &[(parse_quote!(count), "count")],
    );
    println!("def sample (n limit shown : Nat) := min n (limit-shown)");
    assert_eq!(
        body("src/diff.rs", "Changes::record"),
        parse_quote!({
            self.count += 1;
            if self.samples.len() < limit {
                self.samples.push(json!(row));
            }
        })
    );
    let b = body("src/diff.rs", "query");
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        let (left, old) = read(a).context("before")?;
        let (right, new) = read(b).context("after")?;
        result[name] = compare_answers(&left, &right, plan.samples)?;
        result["metrics"][name] = json!({"before":old,"after":new});
    }));
    emit(
        "complete (status completeStatus : Nat)",
        s.ensure("{path} {name}: {:?} {:?}"),
        &[
            (parse_quote!(response.report.status), "status"),
            (parse_quote!(controlled::Status::Complete), "completeStatus"),
        ],
    );
}
