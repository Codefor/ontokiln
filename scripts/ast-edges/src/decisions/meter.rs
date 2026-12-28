use super::*;

// Metered calls forward unchanged pattern arguments and share one scope.
// Project each operator's ordered charge sites separately; polling and
// releases must never be counted as new work.
pub(super) fn extract() {
    let file = "vendor/spareval/src/control.rs";
    let sort = body(file, "Control::sort");
    let sites = Sites::new(&sort);
    let width = sites.local("width");
    let grow = unique(
        sites.exprs.iter().filter_map(|expr| match expr {
            Expr::Binary(b) if matches!(b.op, BinOp::MulAssign(_)) => Some(&*b.right),
            _ => None,
        }),
        "merge growth",
    );
    let span = unique(
        sites.exprs.iter().filter_map(|expr| match expr {
            Expr::MethodCall(m) if m.method == "step_by" => Some(&m.args[0]),
            _ => None,
        }),
        "merge span",
    );
    let guard = unique(sites.exprs.iter().filter_map(|expr| match expr {
        Expr::While(w) if matches!(&*w.cond, Expr::Binary(b) if *b.left == parse_quote!(width)) => Some(&*w.cond),
        _ => None,
    }), "pass guard");
    emit("firstWidth : Nat", width, &[]);
    emit("growth : Nat", grow, &[]);
    emit(
        "span (width : Nat)",
        span,
        &[(parse_quote!(width), "width")],
    );
    emit(
        "mergeMore (width n : Nat)",
        guard,
        &[(parse_quote!(width), "width"), (parse_quote!(n), "n")],
    );
    assert_eq!(
        sort,
        parse_quote!({
            if self.0.is_none() {
                rows.flat_mut().sort_unstable_by(compare);
                return Ok(());
            }
            self.step(Work::Poll)?;
            let n = rows.len();
            if n < 2 {
                return Ok(());
            }
            self.step(Work::SortComparison)?;
            let reverse = compare(&rows[0], &rows[1]) == Ordering::Greater;
            let mut sorted = true;
            for i in 2..n {
                self.step(Work::SortComparison)?;
                if (compare(&rows[i - 1], &rows[i]) == Ordering::Greater) != reverse {
                    sorted = false;
                    break;
                }
            }
            if sorted {
                if reverse {
                    for i in 0..n / 2 {
                        if i % 1024 == 0 {
                            self.step(Work::Poll)?;
                        }
                        rows.swap(i, n - 1 - i);
                    }
                }
                return Ok(());
            }
            let mut order = Rows::new(true);
            let mut tmp = Rows::new(true);
            for i in 0..n {
                if i % 1024 == 0 {
                    self.step(Work::Poll)?;
                }
                order.push(i);
                tmp.push(i);
            }
            let mut width = #width;
            while #guard {
                for lo in (0..n).step_by(#span) {
                    let mid = (lo + width).min(n);
                    let hi = (mid + width).min(n);
                    let (mut left, mut right, mut out) = (lo, mid, lo);
                    while left < mid && right < hi {
                        self.step(Work::SortComparison)?;
                        if compare(&rows[order[left]], &rows[order[right]]) == Ordering::Greater {
                            tmp[out] = order[right];
                            right += 1;
                        } else {
                            tmp[out] = order[left];
                            left += 1;
                        }
                        out += 1;
                    }
                    for rest in [left..mid, right..hi] {
                        for (offset, source) in rest.enumerate() {
                            if offset % 1024 == 0 {
                                self.step(Work::Poll)?;
                            }
                            tmp[out] = order[source];
                            out += 1;
                        }
                    }
                }
                std::mem::swap(&mut order, &mut tmp);
                width *= #grow;
            }
            for dest in 0..n {
                if dest % 1024 == 0 {
                    self.step(Work::Poll)?;
                }
                tmp[order[dest]] = dest;
            }
            for i in 0..n {
                if i % 1024 == 0 {
                    self.step(Work::Poll)?;
                }
                while tmp[i] != i {
                    self.step(Work::Poll)?;
                    let dest = tmp[i];
                    rows.swap(i, dest);
                    tmp.swap(i, dest);
                }
            }
            Ok(())
        }),
        "review {file} Control::sort"
    );
    let file = "crates/reasoner/src/v4/controlled.rs";
    let b = body(file, "Execution::halt");
    let s = Sites::new(&b);
    let latch = s.condition(parse_quote!({
        self.stop.set(Some(status));
    }));
    emit(
        "latch (empty : Bool)",
        latch,
        &[(parse_quote!(self.stop.get().is_none()), "empty")],
    );
    assert_eq!(
        b,
        parse_quote!({
            if #latch {
                self.stop.set(Some(status));
            }
            io::Error::other("query execution stopped")
        }),
        "review Execution::halt"
    );
    let b = body(file, "Execution::check");
    let s = Sites::new(&b);
    let timeout = s.lambda(parse_quote!(self.options.timeout), "is_some_and");
    emit(
        "timeout (elapsed cap : Nat)",
        timeout,
        &[
            (parse_quote!(self.start.elapsed()), "elapsed"),
            (parse_quote!(limit), "cap"),
        ],
    );
    assert_eq!(
        b,
        parse_quote!({
            if let Some(status) = self.stop.get() {
                return Err(self.halt(status));
            }
            if self.options.cancellation.is_cancelled() {
                return Err(self.halt(Status::Cancelled));
            }
            if self
                .options
                .timeout
                .is_some_and(|limit| #timeout)
            {
                return Err(self.halt(Status::TimedOut));
            }
            Ok(())
        }),
        "review Execution::check"
    );
    fixed(
        file,
        "Execution::meter",
        r##"{
        self.requests.set(self.requests.get().saturating_add(1));
        let mut done = false;
        std::iter::from_fn(move || {
            if done {
                return None;
            }
            done = true;
            if let Err(e) = self.check() {
                return Some(Err(e));
            }
            let row = rows.next()?;
            if row.is_ok()
                && let Err(error) = self.charge(
                    &self.scanned,
                    self.options.max_scan_rows,
                    Status::ScanBudgetExceeded,
                )
            {
                return Some(Err(error));
            }
            done = false;
            Some(row)
        })
    }"##,
    );
    fixed(
        file,
        "Metered::execution_probe",
        r##"{
        use spareval::control::Work;
        let scope = self.scope;
        let limits = scope.options;
        Some(std::rc::Rc::new(move |work| {
            // A stopped request denies new work, but dropping its iterators
            // still has to return their reservations to the same scope.
            let stopped = scope.stop.get().is_some() || scope.check().is_err();
            if stopped && !matches!(work, Work::Release(_) | Work::ReleaseConcatBytes(_)) {
                return false;
            }
            let (used, cap, reason) = match work {
                Work::Poll => return true,
                Work::Retain => {
                    if scope
                        .charge(
                            &scope.buffered,
                            limits.max_buffered_rows,
                            Status::BufferBudgetExceeded,
                        )
                        .is_err()
                    {
                        return false;
                    }
                    scope
                        .peak_buffered
                        .set(scope.peak_buffered.get().max(scope.buffered.get()));
                    return true;
                }
                Work::Release(n) => {
                    return scope.release(n).is_ok() && !stopped;
                }
                Work::ReserveConcatBytes(n) => return scope.reserve_concat_bytes(n).is_ok(),
                Work::ReleaseConcatBytes(n) => {
                    return scope.release_concat_bytes(n).is_ok() && !stopped;
                }
                Work::PlanRow => (
                    &scope.plan_rows,
                    limits.max_plan_rows,
                    Status::PlanBudgetExceeded,
                ),
                Work::JoinCandidate => (
                    &scope.join_candidates,
                    limits.max_join_candidates,
                    Status::JoinBudgetExceeded,
                ),
                Work::PathStep => (
                    &scope.path_steps,
                    limits.max_path_steps,
                    Status::PathBudgetExceeded,
                ),
                Work::SortComparison => (
                    &scope.sort_comparisons,
                    limits.max_sort_comparisons,
                    Status::SortBudgetExceeded,
                ),
            };
            scope.charge(used, cap, reason).is_ok()
        }))
    }"##,
    );
    fixed(
        file,
        "Metered::internal_quads_for_pattern",
        r##"{
        self.scope.meter(
            self.source
                .internal_quads_for_pattern(subject, predicate, object, graph),
        )
    }"##,
    );
    fixed(file, "Execution::evaluate_projected_overlay", r##"{
        self.with_overlay(engine, query, view, bindings, added, |rows| {
            self.collect(rows, columns)
        })
    }"##);
    let query = body(file, "Execution::with_overlay");
    let sites = Sites::new(&query);
    let expected: Expr = parse_quote!(Metered {
        source: Dataset {
            pack: &engine.pack,
            view,
            names: delivery::names_for(
                view,
                &engine.named_asserted,
                &engine.named_inferred,
                &engine.named_closure,
            ),
            overlay: &overlay,
            scope: Some(self),
        },
        scope: self,
    });
    assert_eq!(
        sites.local("graph"),
        &expected,
        "review controlled query scan scope"
    );
    fixed(
        file,
        "Metered::internal_named_graphs",
        r##"{
        self.scope.meter(self.source.internal_named_graphs())
    }"##,
    );
    fixed(
        file,
        "Metered::contains_internal_graph_name",
        r##"{
        self.scope.check()?;
        self.source.contains_internal_graph_name(graph)
    }"##,
    );

    let b = body(file, "Metered::execution_probe");
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        scope
            .peak_buffered
            .set(scope.peak_buffered.get().max(scope.buffered.get()));
        return true;
    }));
    println!("def peak (prior held : Nat) := max prior (held+1)");
    let b = body(file, "Execution::release");
    let s = Sites::new(&b);
    let invalid = s.condition(parse_quote!({
        return Err(self.halt(Status::Failed));
    }));
    assert_eq!(
        b,
        parse_quote!({
            let live = self.buffered.get();
            if #invalid {
                return Err(self.halt(Status::Failed));
            }
            self.buffered.set(live - n);
            Ok(())
        }),
        "review {file} Execution::release"
    );
    emit(
        "badRelease (held n : Nat)",
        invalid,
        &[(parse_quote!(live), "held"), (parse_quote!(n), "n")],
    );
    println!("def release (held n : Nat) := held-n");
    let file = "src/engine/controlled.rs";
    fixed(
        file,
        "query",
        r##"{
    Scope::run(options, |scope| query_in_scope(engine, text, view, scope))
}"##,
    );
    fixed(file, "query_with_runtime_limits", r##"{
        Scope::run_with_limits(options, |scope| query_in_scope(engine, text, view, scope))
    }"##);
    fixed(file, "query_in_scope", r##"{
        let parsed = crate::query::parse_local_query(text)?;
        scope.evaluate(&engine.reasoner, &parsed, view, &[])
    }"##);
    fixed(
        file,
        "query_bound",
        r##"{
    let request = bound_request(engine, text, view, parameters, rdf_bindings, values);
    Scope::run(options, |scope| Controlled { request, scope }.run())
}"##,
    );
    fixed(file, "query_bound_with_runtime_limits", r##"{
        let request = bound_request(engine, text, view, parameters, rdf_bindings, values);
        Scope::run_with_limits(options, |scope| Controlled { request, scope }.run())
    }"##);
    fixed(file, "bound_request", r##"{
        BoundRequest {
            engine: &engine.reasoner,
            query: text,
            view,
            parameters,
            rdf_bindings,
            values,
            overlay: &[],
        }
    }"##);
    fixed(file, "query_with_derived_with_runtime_limits", r##"{
    let mut chain = Chain::default();
    let output = Scope::run_with_limits(options, |scope| chain.run(engine, request, None, scope));
    RuntimeDerivedResponse {
        response: chain.finish(output.response, None),
        runtime: output.runtime,
    }
}"##);
    fixed(file, "execute_chain", r##"{
    let mut chain = Chain::default();
    let response = Scope::run(options, |scope| chain.run(engine, request, scenario, scope));
    chain.finish(response, captured)
}"##);
    fixed(file, "Chain::run", r##"{
        self.overlay = engine.derive_overlay(
            request.view,
            request.parameters,
            request.rdf_bindings,
            request.values,
            request.derived,
            Some(Trace {
                scope,
                stages: &mut self.stages,
                scenario,
            }),
        )?;
        self.final_started = true;
        Controlled {
            request: BoundRequest {
                engine: &engine.reasoner,
                query: request.query,
                view: request.view,
                parameters: request.parameters,
                rdf_bindings: request.rdf_bindings,
                values: request.values,
                overlay: &self.overlay,
            },
            scope,
        }
        .run()
    }"##);
    fixed(file, "Chain::finish", r##"{
        if let Some(output) = captured
            && response.report.status == Status::Complete
        {
            *output = self.overlay;
        }
        DerivedResponse {
            answer: response.answer,
            report: DerivedReport {
                total: response.report,
                derived_stages: self.stages,
                final_started: self.final_started,
            },
        }
    }"##);
    fixed(file, "Controlled::run", r##"{
        let query = self.request.prepare()?;
        let (query, columns) = if self.request.has_bindings() && BoundRequest::select(&query) {
            self.request.expose(query)?
        } else {
            (query, None)
        };
        let bindings = self.request.terms()?;
        let columns = columns
            .map(|names| {
                names
                    .into_iter()
                    .map(oxrdf::Variable::new)
                    .collect::<Result<Vec<_>, _>>()
            })
            .transpose()?;
        self.scope.evaluate_projected_overlay(
            self.request.engine,
            &query,
            self.request.view,
            &bindings,
            self.request.overlay,
            columns.as_deref(),
        )
    }"##);
    fixed(
        file,
        "ScenarioInputs::bind_stage",
        r##"{
        let Some(rows) = self.rows.take() else {
            return Ok(Some(self.predicate));
        };
        let Query::Construct { pattern, .. } = query else {
            anyhow::bail!("expected scenario input stage");
        };
        let values = match pattern {
            GraphPattern::Project { inner, .. } => inner.as_mut(),
            other => other,
        };
        let GraphPattern::Values { bindings, .. } = values else {
            anyhow::bail!("expected scenario input table");
        };
        *bindings = rows;
        Ok(None)
    }"##,
    );

    let file = "vendor/spareval/src/control.rs";
    fixed(
        file,
        "Control::step",
        r##"{
        if self.0.as_ref().is_some_and(|probe| !probe(work)) {
            Err(QueryEvaluationError::Cancelled)
        } else {
            Ok(())
        }
    }"##,
    );
    fixed(
        file,
        "Control::buffer",
        r##"{
        Buffer {
            control: self.clone(),
            held: 0,
        }
    }"##,
    );
    fixed(
        file,
        "Buffer::retain",
        r##"{
        if self.control.0.is_some() {
            self.control.step(Work::Retain)?;
            self.held += 1;
        }
        Ok(())
    }"##,
    );
    fixed(
        file,
        "Buffer::release",
        r##"{
        if count > 0 && self.control.0.is_some() {
            self.held -= count;
            drop(self.control.step(Work::Release(count)));
        }
    }"##,
    );
    fixed(
        file,
        "Buffer::drop",
        r##"{
        self.release(self.held);
    }"##,
    );
    fixed(
        file,
        "Buffer::insert",
        r##"{
        if self.control.0.is_some() {
            if seen.contains(&item) {
                return Ok(false);
            }
            self.retain()?;
        }
        Ok(seen.insert(item))
    }"##,
    );
    fixed(
        file,
        "Buffer::extend",
        r##"{
        if self.control.0.is_none() {
            target.extend(rows);
            return Ok(());
        }
        let mut status = Ok(());
        target.extend(rows.take_while(|_| {
            status = self.retain();
            status.is_ok()
        }));
        status
    }"##,
    );

    let mut hooks = Vec::new();
    for path in ["vendor/spareval/src/eval.rs", file] {
        for (name, methods) in read(path) {
            for (_, block) in methods {
                let mut events = Vec::new();
                for e in Sites::new(&block).exprs {
                    match e {
                        Expr::Path(p)
                            if p.path.segments.len() == 2 && p.path.segments[0].ident == "Work" =>
                        {
                            events.push(p.path.segments[1].ident.to_string())
                        }
                        Expr::MethodCall(m)
                            if *m.receiver == parse_quote!(buffer)
                                || *m.receiver == parse_quote!(self.buffer) =>
                        {
                            events.push(m.method.to_string())
                        }
                        _ => {}
                    }
                }
                if !events.is_empty() {
                    hooks.push(format!("{name} {}", events.join(" ")));
                }
            }
        }
    }
    assert_eq!(hooks.join("\n"),"AccumulatorWrapper::accumulate insert insert insert
CartesianProductJoinIterator::next JoinCandidate
ForLoopLeftJoinIterator::next JoinCandidate
GroupConcatAccumulator::accumulate ReserveConcatBytes
GroupConcatAccumulator::take_concat ReleaseConcatBytes
HashJoinIterator::next JoinCandidate
HashLeftJoinIterator::next release JoinCandidate retain
SimpleEvaluator::build_graph_pattern_evaluator Poll Poll JoinCandidate JoinCandidate extend Poll Poll Poll extend JoinCandidate extend JoinCandidate extend JoinCandidate extend extend Poll release insert retain retain release release
SimpleEvaluator::graph_pattern_evaluator Poll Poll PlanRow
look_in_transitive_closure PathStep Poll PathStep
transitive_closure PathStep Poll Poll PathStep
Buffer::release Release
Buffer::retain Retain
Control::sort Poll SortComparison SortComparison Poll Poll SortComparison Poll Poll Poll Poll","review operation, charge and release sites");
    let file = "vendor/spareval/src/eval.rs";
    // The ORDER BY error path polls without charging a row. The event list
    // alone cannot distinguish the live branch from an inverted stop guard.
    let build = body(file, "SimpleEvaluator::build_graph_pattern_evaluator");
    super::hash_join::extract(&build);
    assert_eq!(
        *Sites::new(&build).condition(parse_quote!({
            errors.push(Err(error));
        })),
        parse_quote!(control.step(Work::Poll).is_ok()),
        "review ORDER BY deferred error guard"
    );
    // A latched stop on either side must release the build rows before
    // allocating a stopped iterator, without dropping ordinary live errors.
    Sites::new(&build).sequence(parse_quote!({
        if let Err(error) = buffer
            .extend(
                &mut built_values,
                build(from.clone()).filter_map(|result| match result {
                    Ok(result) => Some(result),
                    Err(error) => {
                        control.step(Work::Poll).ok()?;
                        errors.push(Err(error));
                        None
                    }
                }),
            )
            .and_then(|()| control.step(Work::Poll))
        {
            drop(errors);
            drop(built_values);
            return Box::new(once(Err(error)));
        }
        if built_values.is_empty() && errors.is_empty() {
            return Box::new(empty());
        }
        let mut probe_iter = probe(from).peekable();
        let empty_probe = probe_iter.peek().is_none();
        if let Err(error) = control.step(Work::Poll) {
            drop(probe_iter);
            drop(errors);
            drop(built_values);
            return Box::new(once(Err(error)));
        }
    }));
    let b = body(file, "SimpleEvaluator::graph_pattern_evaluator");
    let s = Sites::new(&b);
    let ok=unique(s.exprs.iter().filter_map(|e|match e {
        Expr::If(c) if matches!(&*c.cond,Expr::Binary(op) if *op.left==parse_quote!(row.is_ok()))=>Some(&*c.cond),
        _=>None
    }),"output event");
    emit(
        "planDenied (ok allowed : Bool)",
        ok,
        &[
            (parse_quote!(row.is_ok()), "ok"),
            (parse_quote!(probe(Work::PlanRow)), "allowed"),
        ],
    );
}
