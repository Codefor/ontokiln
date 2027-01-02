use super::*;

pub(super) fn extract() {
    let scope = "crates/reasoner/src/v4/controlled.rs";
    let bound = body(scope, "within_runtime_limit");
    let Expr::MethodCall(admit) = tail(&bound) else {
        panic!("expected the runtime admission guard");
    };
    assert_eq!(admit.method, "then_some");
    assert_eq!(admit.args.len(), 1);
    assert_eq!(admit.args[0], parse_quote!(next));
    assert_eq!(
        bound,
        parse_quote!({
            let next = used.checked_add(amount)?;
            #admit
        })
    );
    emit(
        "runtimeFits (next limit : Nat) : Bool",
        &admit.receiver,
        &[
            (parse_quote!(next), "next"),
            (parse_quote!(limit.unwrap_or(usize::MAX)), "limit"),
        ],
    );

    let reserve = body(scope, "Execution::reserve_concat_bytes");
    Sites::new(&reserve).sequence(parse_quote!({
        let Some(next) = within_runtime_limit(
            budget.concat_bytes.get(),
            amount,
            budget.options.max_group_concat_bytes,
        ) else {
            budget.exhausted.set(Some(RuntimeLimit::GroupConcatBytes));
            return Err(self.halt(Status::BufferBudgetExceeded));
        };
        budget.concat_bytes.set(next);
        budget.concat_peak.set(budget.concat_peak.get().max(next));
        Ok(())
    }));
    fixed(
        scope,
        "Execution::charge_work",
        r#"{
        let Some(budget) = &self.runtime else {
            return Ok(());
        };
        let Some(limit) = budget.options.max_total_work else {
            return Ok(());
        };
        let Some(next) = within_runtime_limit(budget.total_work.get(), amount, Some(limit)) else {
            budget.work_stopped.set(true);
            return Err(self.halt(Status::Failed));
        };
        budget.total_work.set(next);
        Ok(())
    }"#,
    );
    let native = body(scope, "Execution::charge_native_shacl");
    Sites::new(&native).sequence(parse_quote!({
        self.check()?;
        let Some(next) = within_runtime_limit(
            budget.shacl_total.get(),
            amount,
            budget.options.max_native_shacl_work,
        ) else {
            budget.exhausted.set(Some(RuntimeLimit::NativeShaclWork));
            return Err(self.halt(Status::Failed));
        };
        self.charge_work(amount)?;
        let current = match stage {
            NativeShaclStage::Graph => &budget.shacl_graph,
            NativeShaclStage::Constraint => &budget.shacl_constraints,
            NativeShaclStage::Report => &budget.shacl_report,
        };
        current.set(current.get() + amount);
        budget.shacl_total.set(next);
        Ok(())
    }));
    fixed(
        scope,
        "Execution::release_concat_bytes",
        r#"{
            let Some(budget) = &self.runtime else {
                return Ok(());
            };
            let Some(next) = budget.concat_bytes.get().checked_sub(amount) else {
                return Err(self.halt(Status::Failed));
            };
            budget.concat_bytes.set(next);
            Ok(())
        }"#,
    );

    let class = body("src/shacl.rs", "visit_class_rows");
    let sites = Sites::new(&class);
    let charge = unique(
        sites.exprs.iter().filter_map(|expr| match expr {
            Expr::Call(call) if *call.func == parse_quote!(charge_native) => Some(&call.args[2]),
            _ => None,
        }),
        "physical class projection charge",
    );
    assert_eq!(
        class,
        parse_quote!({
            check()?;
            let view = targets::data_view();
            let width = pack
                .matching(Some(subject), Some(predicate), None, None, view)
                .size_hint()
                .1
                .expect("bounded physical Pack range");
            let Some(left) = remaining.checked_sub(width) else {
                return Ok(false);
            };
            charge_native(scope, NativeShaclStage::Graph, #charge)?;
            *remaining = left;
            for row in pack.checked_union_triples(Some(subject), Some(predicate), None, view, check) {
                visit(row?)?;
            }
            Ok(true)
        }),
        "review visit_class_rows before physical scanning"
    );
    emit(
        "classWidth (width : Nat) : Nat",
        charge,
        &[(parse_quote!(width), "width")],
    );

    let eval = "vendor/spareval/src/eval.rs";
    let append = body(eval, "GroupConcatAccumulator::accumulate");
    Sites::new(&append).sequence(parse_quote!({
        let separator = if self.language.is_some() {
            &self.separator
        } else {
            ""
        };
        let bytes = separator
            .len()
            .checked_add(value.len())
            .ok_or(QueryEvaluationError::Cancelled)?;
        if bytes != 0 {
            self.control.step(Work::ReserveConcatBytes(bytes))?;
        }
        if let Some(lang) = &self.language {
            if *lang != e_language {
                self.language = Some(None)
            }
        } else {
            self.language = Some(e_language)
        }
        concat.push_str(separator);
        concat.push_str(&value);
        Ok(())
    }));
    fixed(
        eval,
        "GroupConcatAccumulator::take_concat",
        r#"{
            let value = self.concat.take()?;
            if !value.is_empty() {
                drop(self.control.step(Work::ReleaseConcatBytes(value.len())));
            }
            Some(value)
        }"#,
    );
    fixed(
        eval,
        "GroupConcatAccumulator::finish",
        r#"{
            self.take_concat()
                .map(|result| build_plain_literal(result, self.language.take().flatten()))
        }"#,
    );
    fixed(
        eval,
        "GroupConcatAccumulator::drop",
        "{ drop(self.take_concat()); }",
    );
    fixed(
        "src/shacl/native_meter.rs",
        "NativeMeter::evaluate",
        r##"{
        let work = value_nodes
            .iter()
            .try_fold(0usize, |work, (_, values)| {
                self.scope.check()?;
                work.checked_add(values.len().max(1))
                    .ok_or_else(|| std::io::Error::other("native SHACL input size overflow"))
            })
            .map_err(ValidateError::IO)?;
        self.scope
            .charge_native_shacl(NativeShaclStage::Constraint, work.max(1))
            .map_err(ValidateError::IO)?;
        let validator = ShaclComponent::new(component);
        let rows = validator
            .deref()
            .validate_native(
                component,
                shape,
                store,
                self,
                value_nodes,
                source_shape,
                path,
                schema,
            )
            .map_err(|source| ValidateError::ConstraintError {
                component: component.to_string(),
                source,
            })?;
        self.scope.check().map_err(ValidateError::IO)?;
        Ok(rows)
    }"##,
    );
    println!(
        "def nativeWork (sizes : List Nat) : Nat :=
  max (sizes.foldl (fun used size => used + max size 1) 0) 1"
    );
    fixed(
        "src/shacl/native_meter.rs",
        "NativeMeter::path",
        r##"{
        self.scope
            .charge_native_shacl(NativeShaclStage::Graph, 1)
            .map_err(ValidateError::IO)?;
        let nodes = self.runner.path(store, shape, focus)?;
        self.scope.check().map_err(ValidateError::IO)?;
        Ok(nodes)
    }"##,
    );
}
