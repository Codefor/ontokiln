use super::*;

fn cached_result<'a>(block: &'a Block, label: &str) -> &'a Expr {
    unique(
        block.stmts.iter().filter_map(|stmt| match stmt {
            Stmt::Expr(Expr::If(site), None) => match site.then_branch.stmts.as_slice() {
                [Stmt::Expr(Expr::Return(ret), Some(_))] => match ret.expr.as_deref() {
                    Some(Expr::Call(call)) if *call.func == parse_quote!(Ok) => call.args.first(),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }),
        label,
    )
}

pub(super) fn extract() {
    let file = "src/shacl.rs";
    fixed(
        file,
        "Option::poll",
        "{ crate::rdf_graph::check_scope(*self) }",
    );
    fixed(
        file,
        "first_report_focus",
        r#"{
            let (key, focus) = row.as_object()?.iter().next()?;
            (key == "focus_node" && focus.is_string()).then_some(focus)
        }"#,
    );
    fixed(
        file,
        "encode_report_keys",
        r#"{
            left_key.clear();
            right_key.clear();
            serde_json::to_writer(left_key, left).expect("JSON value written to a vector");
            serde_json::to_writer(right_key, right).expect("JSON value written to a vector");
        }"#,
    );
    fixed(
        file,
        "Value::sort",
        r#"{
            profile::begin_report();
            rows.sort_by(compare_report_rows());
        }"#,
    );
    let maker = body(file, "compare_report_rows");
    let Expr::Closure(closure) = tail(&maker) else {
        panic!("expected SHACL row comparison closure");
    };
    let Expr::Block(comparison) = &*closure.body else {
        panic!("expected SHACL row comparison block");
    };
    let comparison = &comparison.block;
    let cmp = tail(comparison);
    let Expr::MethodCall(order) = cmp else {
        panic!("expected SHACL violation key comparison");
    };
    assert_eq!(order.method, "cmp");
    assert_eq!(order.args.len(), 1);
    let left = term(
        &order.receiver,
        &[
            (parse_quote!(left_key), "left"),
            (parse_quote!(right_key), "right"),
        ],
    );
    let right = term(
        &order.args[0],
        &[
            (parse_quote!(&left_key), "left"),
            (parse_quote!(&right_key), "right"),
        ],
    );
    println!(
        "def shaclViolationOrder (left right : List UInt8) : Ordering := compare {left} {right}"
    );
    let comparison_sites = Sites::new(comparison);
    let Expr::If(preview) = comparison_sites.local("have_focus_order") else {
        panic!("expected SHACL sort focus preview");
    };
    let safe = tail(&preview.then_branch);
    emit(
        "shaclFocusPrefixSafe (leftStarts rightStarts : Bool) : Bool",
        safe,
        &[
            (parse_quote!(left_key.starts_with(&right_key)), "leftStarts"),
            (
                parse_quote!(right_key.starts_with(&left_key)),
                "rightStarts",
            ),
        ],
    );
    let full = comparison_sites.condition(parse_quote!({
        encode_report_keys(left, right, &mut left_key, &mut right_key);
    }));
    emit(
        "shaclUseWholeRow (haveFocusOrder : Bool) : Bool",
        full,
        &[(parse_quote!(have_focus_order), "haveFocusOrder")],
    );
    println!(
        "def shaclReportOrder (focus : Option (List UInt8 × List UInt8))
          (wholeLeft wholeRight scratchLeft scratchRight : List UInt8) : Ordering :=
          let (previewLeft, previewRight, safe) := match focus with
            | none => (scratchLeft, scratchRight, false)
            | some (left, right) =>
              (left, right, shaclFocusPrefixSafe (right.isPrefixOf left) (left.isPrefixOf right))
          if shaclUseWholeRow safe then shaclViolationOrder wholeLeft wholeRight
          else shaclViolationOrder previewLeft previewRight"
    );
    assert_eq!(
        maker,
        parse_quote!({
            let mut left_key = Vec::new();
            let mut right_key = Vec::new();
            move |left, right| {
                let have_focus_order = if let (Some(a), Some(b)) =
                    (first_report_focus(left), first_report_focus(right))
                    && a != b
                {
                    encode_report_keys(a, b, &mut left_key, &mut right_key);
                    #safe
                } else {
                    false
                };
                if #full {
                    encode_report_keys(left, right, &mut left_key, &mut right_key);
                }
                #cmp
            }
        }),
        "review SHACL violation sort and serializer inputs"
    );
    let pair = body("src/shacl/pairs.rs", "Composed::pairs");
    Sites::new(&pair).sequence(parse_quote!({
        let mut others = BTreeSet::new();
        self.data
            .visit_objects(focus, predicate, self.queries.scope(), |right| {
                if query.is_some() {
                    for left in values {
                        charge(left, right)?;
                    }
                } else {
                    charge("", right)?;
                }
                others.insert(right.to_owned());
                Ok(())
            })?;
    }));
    let b = body(file, "Composed::evaluate");
    let hit = cached_result(&b, "cached SHACL report");
    emit(
        "cachedShaclReport {R : Type} (rows : List R) : List R",
        hit,
        &[
            (parse_quote!(rows.clone()), "rows"),
            (parse_quote!(Vec::new()), "[]"),
        ],
    );
    assert_eq!(
        b,
        parse_quote!({
            self.queries.check()?;
            if let Some(rows) = self.cached_rows(shape, focus) {
                return Ok(#hit);
            }
            self.evaluate_key(Self::visit_key(shape, focus))
        }),
        "review Composed::evaluate",
    );
    let b = body(file, "Composed::conforms");
    let hit = cached_result(&b, "cached SHACL conformance");
    emit(
        "cachedShaclConforms (empty : Bool) : Bool",
        hit,
        &[(parse_quote!(rows.is_empty()), "empty")],
    );
    assert_eq!(
        b,
        parse_quote!({
            self.queries.check()?;
            if let Some(rows) = self.cached_rows(shape, focus) {
                return Ok(#hit);
            }
            self.evaluate_key(Self::visit_key(shape, focus))
                .map(|rows| rows.is_empty())
        }),
        "review Composed::conforms",
    );
    let lookup = body(file, "Composed::cached_rows");
    let Expr::MethodCall(inner) = tail(&lookup) else {
        panic!("review SHACL cache focus lookup");
    };
    let Expr::Field(foci) = inner.receiver.as_ref() else {
        panic!("review SHACL cache focus lookup");
    };
    let Expr::Try(shape_lookup) = foci.base.as_ref() else {
        panic!("review SHACL cache shape lookup");
    };
    let Expr::MethodCall(outer) = shape_lookup.expr.as_ref() else {
        panic!("review SHACL cache shape lookup");
    };
    let shape_key = unique(outer.args.iter(), "SHACL cache shape key");
    let focus_key = unique(inner.args.iter(), "SHACL cache focus key");
    assert_eq!(
        lookup,
        parse_quote!({ self.cache.get(#shape_key)?.cache.get(#focus_key) }),
        "review Composed::cached_rows",
    );
    let keys = [(parse_quote!(shape), "shape"), (parse_quote!(focus), "focus")];
    println!(
        "def shaclCacheKey (shape focus : Nat) : Nat × Nat := ({}, {})",
        term(shape_key, &keys),
        term(focus_key, &keys),
    );
    let b = body(file, "validate_data");
    let s = Sites::new(&b);
    let Expr::Array(links) = s.local("links") else {
        panic!()
    };
    println!(
        "def links : List String := [{}]",
        links
            .elems
            .iter()
            .map(|e| term(e, &[]))
            .collect::<Vec<_>>()
            .join(",")
    );
    emit(
        "depth (limit : Nat)",
        s.ensure("invalid SHACL validation depth"),
        &[(parse_quote!(max_depth), "limit")],
    );
    let b = body(file, "native_path");
    let s = Sites::new(&b);
    emit(
        "reversePath (rev : Bool)",
        s.condition(parse_quote!({
            steps.reverse();
        })),
        &[(parse_quote!(reversed), "rev")],
    );
    let b = body(file, "value_graph");
    assert_eq!(
        *Sites::new(&b).local("wrong_path"),
        parse_quote!(match (shape.path(), path) {
            (None, None) => false,
            (Some(SHACLPath::Predicate { pred }), Some(path)) => path != iri(pred.as_str()),
            _ => true,
        })
    );
    let sites = Sites::new(&b);
    assert_eq!(
        *sites.local("value_local"),
        parse_quote!(|component: &ComponentIR| {
            matches!(
                component,
                ComponentIR::MinCount(_)
                    | ComponentIR::MaxCount(_)
                    | ComponentIR::NodeKind(_)
                    | ComponentIR::Datatype(_)
                    | ComponentIR::MinInclusive(_)
                    | ComponentIR::MaxInclusive(_)
                    | ComponentIR::MinExclusive(_)
                    | ComponentIR::MaxExclusive(_)
                    | ComponentIR::MinLength(_)
                    | ComponentIR::MaxLength(_)
                    | ComponentIR::Pattern(_)
                    | ComponentIR::UniqueLang(_)
                    | ComponentIR::In(_)
            )
        })
    );
    assert_eq!(
        *sites.local("has_class"),
        parse_quote!(shape.components().iter().any(|component| !value_local(component)))
    );
    // The first guard decides the common path and component eligibility.
    // Later guards handle the class-specific source and range limit.
    let guard = b
        .stmts
        .iter()
        .find_map(|stmt| match stmt {
            Stmt::Expr(Expr::If(guard), _) => Some(guard),
            _ => None,
        })
        .expect("missing native projection eligibility guard");
    assert_eq!(
        guard.then_branch,
        parse_quote!({
            return Ok(None);
        })
    );
    assert!(guard.else_branch.is_none());
    emit(
        "wholeGraph (wrong closed reified nested empty allLocal : Bool)",
        &guard.cond,
        &[
            (parse_quote!(wrong_path), "wrong"),
            (parse_quote!(shape.closed()), "closed"),
            (parse_quote!(shape.reifier_info().is_some()), "reified"),
            (parse_quote!(!shape.property_shapes().is_empty()), "nested"),
            (parse_quote!(shape.components().is_empty()), "empty"),
            (
                parse_quote!(shape.components().iter().all(|component| value_local(component) || matches!(component, ComponentIR::Class(_)))),
                "allLocal",
            ),
        ],
    );
    let mut adapter = body(file, "ValidationReport::into_value");
    let fields = Sites::new(&adapter);
    let rows = fields.local("violations");
    let Expr::Call(array) = rows else {
        panic!("expected SHACL violation array");
    };
    assert_eq!(*array.func, parse_quote!(Value::Array));
    assert_eq!(array.args.len(), 1);
    emit(
        "shaclViolationRows {R : Type} (rows coverage : List R) : List R",
        &array.args[0],
        &[
            (parse_quote!(result.violations), "rows"),
            (parse_quote!(coverage.clone()), "coverage"),
        ],
    );
    let slot = unique(
        adapter.stmts.iter_mut().filter(|stmt| {
            matches!(stmt, Stmt::Local(local)
                if local.pat == parse_quote!(violations))
        }),
        "SHACL violation array binding",
    );
    *slot = parse_quote!(let violations = Value::Array(result.violations););
    assert_eq!(
        adapter,
        parse_quote!({
            let coverage = result.coverage;
            let violations = Value::Array(result.violations);
            Value::Object(
                [
                    ("conforms".into(), Value::Bool(result.conforms)),
                    ("violations".into(), violations),
                    ("coverage".into(), Value::Array(coverage)),
                    ("target_count".into(), Value::from(result.target_count)),
                    ("kernel".into(), result.kernel),
                    ("engine".into(), result.engine),
                ]
                .into_iter()
                .collect(),
            )
        }),
        "review ordinary SHACL report projection"
    );
    fixed(
        file,
        "validate_composed",
        r##"{
    let schema_configuration = if caches.is_some() {
        let mut hash = Sha256::new();
        if let Some(shapes) = shapes.external() {
            hash.update((shapes.triples.len() as u64).to_le_bytes());
            for term in shapes.triples.iter().flatten() {
                hash.update((term.len() as u64).to_le_bytes());
                hash.update(term.as_bytes());
            }
        } else {
            hash.update(b"embedded");
        }
        hash.update((reachable.len() as u64).to_le_bytes());
        for term in reachable {
            hash.update((term.len() as u64).to_le_bytes());
            hash.update(term.as_bytes());
        }
        format!("{:x}", hash.finalize())
    } else {
        String::new()
    };
    let (schemas, cache, active, visits) = isolation::validation();
    let unique_visits = distinct_report_visits(foci, shapes, || queries.check())?;
    let context = Composed {
        data,
        queries,
        shapes,
        reachable,
        native: None,
        native_cache: caches.map(|c| c.native),
        schema_cache: caches.map(|c| c.schemas),
        schema_configuration,
        schemas,
        paths: BTreeMap::new(),
        singleton_passes: BTreeMap::new(),
        singleton_count: 0,
        without_custom_constraints: BTreeSet::new(),
        cache,
        unique_visits,
        active,
        visits,
        max_depth: limits.max_depth,
        work_budget: limits.work_budget,
    };
    let result = match queries.scope() {
        Some(scope) => report::aggregate_checked(foci, context, Some(scope))?,
        None => report::aggregate(foci, context)?,
    };
    let coverage = result
        .coverage
        .iter()
        .map(|group| {
            json!({
                "shape": value(&group.shape),
                "target_count": group.nodes.len(),
                "focus_nodes": group.nodes
            })
        })
        .collect::<Vec<_>>();
    Ok(Validation {
        checked: result.checked,
        count: result.count,
        conforms: result.conforms,
        report: ValidationReport {
            conforms: result.conforms,
            coverage,
            engine: json!({"name": "ontokiln-rust-shacl", "version": env!("CARGO_PKG_VERSION")}),
            kernel: crate::identity::kernel(),
            target_count: result.targets,
            violations: result.violations,
        },
    })
}"##,
    );

    assert!(
        crate::api::schema_cache(&read(file)),
        "route check failed: review {file} SchemaCache::get_or_compile"
    );

    println!("def framed (term : List UInt8) := (term.length, term)");
    let file = "src/scenario.rs";
    let b = body(file, "worlds");
    let s = Sites::new(&b);
    emit(
        "worldRequest (axes limit : Nat)",
        s.ensure("invalid input or world limit"),
        &[
            (parse_quote!(domains.len()), "axes"),
            (parse_quote!(limit), "limit"),
        ],
    );
    emit(
        "domain (unique values : Nat)",
        s.ensure("empty or duplicate domain for {name}"),
        &[
            (parse_quote!(values.is_empty()), "decide (values = 0)"),
            (parse_quote!(unique.len()), "unique"),
            (parse_quote!(values.len()), "values"),
        ],
    );
    let domain = s.ensure("empty or duplicate domain for {name}");
    // Preserve the joint punctuation in the macro's raw token stream.
    let canonical: Stmt = syn::parse_str(
        r#"ensure!(
        term(name, true)?.to_string() == *name,
        "input keys require canonical IRIs"
    );"#,
    )
    .unwrap();
    assert_eq!(
        b,
        parse_quote!({
            let domains = &request.program.domains;
            ensure!(
                domains.len() <= 128 && limit > 0,
                "invalid input or world limit"
            );
            ensure!(
                request.known.keys().all(|k| domains.contains_key(k)),
                "undeclared scenario input"
            );
            let mut result = vec![Assignments::new()];
            let mut unknown = Vec::new();
            for (name, values) in domains {
                #canonical
                let values = values
                    .iter()
                    .map(|v| term(v, false).map(|t| t.to_string()))
                    .collect::<Result<Vec<_>>>()?;
                let unique: BTreeSet<_> = values.iter().collect();
                ensure!(
                    #domain,
                    "empty or duplicate domain for {name}"
                );
                let allowed = if let Some(raw) = request.known.get(name) {
                    let known = term(raw, false)?.to_string();
                    ensure!(values.contains(&known), "value outside domain for {name}");
                    vec![known]
                } else {
                    unknown.push(name.clone());
                    values
                };
                ensure!(
                    result.len() <= limit.min(4096) / allowed.len(),
                    "scenario world limit exceeded"
                );
                let mut next = Vec::new();
                for previous in result {
                    for value in &allowed {
                        let mut complete = previous.clone();
                        complete.insert(name.clone(), value.clone());
                        next.push(complete);
                    }
                }
                result = next;
            }
            Ok((result, unknown))
        }),
        "review scenario::worlds"
    );
    let b = body(file, "summarize");
    let sites = Sites::new(&b);
    let select_min = sites.local("min");
    let publish: Stmt = syn::parse_str(
        r#"rows.push(
        json!({"row":serde_json::from_str::<Value>(key)?, "min":min,"max":max,
        "witnesses":witnesses,"status":if min>0 {"certain"} else {"possible"}}),
    );"#,
    )
    .unwrap();
    assert_eq!(
        b,
        parse_quote!({
            let mut bounds = BTreeMap::new();
            for b in bags {
                for (key, &count) in b {
                    let entry = bounds.entry(key).or_insert((0_usize, count, count));
                    entry.0 += 1;
                    entry.1 = entry.1.min(count);
                    entry.2 = entry.2.max(count);
                }
            }
            let mut affects = Vec::new();
            let mut evidence = BTreeMap::<&str, BTreeMap<&str, [usize; 2]>>::new();
            for name in unknown {
                let mut groups = BTreeMap::new();
                let mut changed = false;
                for (index, (assignment, b)) in worlds.iter().zip(bags).enumerate() {
                    let rest: Vec<_> = assignment.iter().filter(|(key, _)| *key != name).collect();
                    if let Some(previous) = groups.insert(rest, index) {
                        let other = &bags[previous];
                        for key in b.keys().chain(other.keys()) {
                            if b.get(key) != other.get(key) {
                                changed = true;
                                evidence
                                    .entry(key)
                                    .or_default()
                                    .entry(name)
                                    .or_insert([previous, index]);
                            }
                        }
                    }
                }
                if changed {
                    affects.push(name);
                }
            }
            let mut rows = Vec::new();
            for (key, (seen, min, max)) in bounds {
                let min = #select_min;
                let witnesses = evidence.remove(key.as_str()).unwrap_or_default();
                #publish
            }
            Ok(json!({"rows":rows,"unknown":unknown,"affects_results":affects}))
        }),
        "review scenario::summarize"
    );
    println!("def differences (a b : Option Nat) := decide (a ≠ b)");
    let b = body(file, "evaluate");
    let s = Sites::new(&b);
    let inject = s.local("inject");
    emit(
        "inject (fixed domains : Nat)",
        inject,
        &[
            (parse_quote!(fixed.is_empty()), "decide (fixed=0)"),
            (
                parse_quote!(program.domains.is_empty()),
                "decide (domains=0)",
            ),
        ],
    );
    emit(
        "completeWorld (status completeStatus : Nat)",
        s.ensure("world {}: {:?} {:?}"),
        &[
            (parse_quote!(report.status), "status"),
            (parse_quote!(Status::Complete), "completeStatus"),
        ],
    );
    fixed(
        file,
        "term",
        r##"{
    match raw.parse::<Term>().context("invalid scenario RDF term")? {
        Term::NamedNode(n) => Ok(n.into()),
        Term::Literal(l) if !iri => Ok(l.into()),
        _ => bail!("expected an IRI for subject/predicate, IRI or literal for object"),
    }
}"##,
    );
    fixed(
        file,
        "row",
        r##"{
    Ok(vec![Some(term(s, true)?), Some(p), Some(term(o, false)?)])
}"##,
    );
    fixed(
        file,
        "bag",
        r##"{
    let mut counts = Bag::new();
    if let Some(found) = answer["boolean"].as_bool() {
        if found {
            counts.insert("true".to_string(), 1);
        }
    } else {
        for value in answer["results"]["bindings"]
            .as_array()
            .context("missing scenario rows")?
        {
            let mut normalized = value.clone();
            normalized.sort_all_objects();
            *counts
                .entry(serde_json::to_string(&normalized)?)
                .or_default() += 1;
        }
    }
    Ok(counts)
}"##,
    );
    fixed(
        file,
        "evaluate",
        r##"{
    let started = Instant::now();
    let program = &request.program;
    let meta = engine.pack().metadata();
    let predicate = term(&program.input_predicate, true)?;
    let reserved = Term::from(predicate.clone());
    ensure!(
        meta.fixpoint_reached && engine.pack().term_id(&predicate.to_string()).is_none(),
        "incomplete snapshot or reserved predicate collision"
    );
    ensure!(
        program.derived.len() < 32,
        "at most 31 derived queries plus scenario inputs"
    );
    let scope = match view {
        View::Asserted => "asserted",
        View::Inferred => "inferred",
        View::Closure => "closure",
    };
    let digest = |v: &[u8]| format!("{:x}", Sha256::digest(v));
    let version = digest(&serde_json::to_vec(&(
        "ontokiln-scenario/v1",
        meta,
        scope,
        program,
    ))?);
    ensure!(
        request
            .expect_version
            .as_ref()
            .is_none_or(|v| v == &version),
        "scenario version mismatch"
    );
    check_time(&limits.query, started)?;
    let (worlds, unknown) = worlds(request, limits.max_worlds)?;
    let mut fixed = Vec::new();
    for [s, p, o] in &request.facts {
        let p = term(p, true)?;
        ensure!(p != predicate, "temporary facts may not override inputs");
        fixed.push(row(s, p, o)?);
    }
    let mut options = limits.query.clone();
    options.allow_truncation = false;
    let mut facts = limits.max_derived_facts;
    let mut intermediate = limits.max_intermediate_rows;
    let mut queries = program.derived.clone();
    let inject = !fixed.is_empty() || !program.domains.is_empty();
    if inject {
        queries.insert(0, INJECT.to_string());
    }
    let mut alternatives = Vec::new();
    let mut bags = Vec::new();
    let mut measurements = Vec::new();
    for (i, assignment) in worlds.iter().enumerate() {
        check_time(&limits.query, started)?;
        let mut rows = fixed.clone();
        for (key, value) in assignment {
            rows.push(row(key, predicate.clone(), value)?);
        }
        options.timeout = limits
            .query
            .timeout
            .map(|t| t.saturating_sub(started.elapsed()));
        let mut overlay = Vec::new();
        let response = controlled::execute_chain(
            engine,
            DerivedRequest {
                query: &program.query,
                view,
                parameters: &Default::default(),
                rdf_bindings: &Default::default(),
                values: &[],
                derived: DerivedOptions {
                    queries: &queries,
                    max_derived_facts: facts,
                    max_intermediate_rows: intermediate,
                },
            },
            &options,
            Some(controlled::ScenarioInputs {
                predicate: &reserved,
                rows: inject.then_some(rows),
            }),
            request.trace.then_some(&mut overlay),
        );
        let report = &response.report.total;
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
        let mut world = json!({"requires":assignment,"answer":answer});
        let mut offset = 0;
        let mut steps = Vec::new();
        for stage in &response.report.derived_stages {
            facts = facts
                .checked_sub(stage.distinct_facts as u64)
                .context("fact budget")?;
            intermediate = intermediate
                .checked_sub(stage.intermediate_rows)
                .context("intermediate budget")?;
            if request.trace {
                let end = offset + stage.distinct_facts;
                let mut triples = overlay[offset..end]
                    .iter()
                    .map(|t| t.each_ref().map(ToString::to_string))
                    .collect::<Vec<_>>();
                triples.sort();
                steps.push(json!({"stage":stage.index,"source":if inject && stage.index==1 {"inputs"}else{"derived"},
                              "query_sha256":digest(queries[stage.index-1].as_bytes()),"facts":triples}));
                offset = end;
            }
        }
        if request.trace {
            world["overlay"] = json!(steps);
        }
        alternatives.push(world);
        if options.analyze {
            measurements.push(response.report);
        }
    }
    let mut summary = summarize(&worlds, &bags, &unknown)?;
    if alternatives[0]["answer"]["boolean"].is_boolean() {
        let n = bags.iter().filter(|b| !b.is_empty()).count();
        summary["ask"] = json!(if n == 0 {
            "certain_false"
        } else if n == bags.len() {
            "certain_true"
        } else {
            "unknown"
        });
    }
    check_time(&limits.query, started)?;
    let mut result = json!({"format":"ontokiln-scenario/v1","version":version,"view":scope,
        "semantic_fingerprint":meta.semantic_fingerprint,
        "request_sha256":digest(&serde_json::to_vec(&(&version,&request.known,&request.facts,request.trace))?),
        "summary":summary,"alternatives":alternatives});
    if options.analyze {
        result["metrics"] = json!(measurements);
    }
    Ok(result)
}"##,
    );

    let file = "crates/compiler/src/v4_materialize/incremental.rs";
    fixed(
        file,
        "rebuild",
        r##"{
    ensure!(
        previous.metadata().fixpoint_reached,
        "incomplete previous Pack"
    );
    let (input, reused_documents) = reuse::prepare(previous, sources, &mut start)?;
    let mut report = Report {
        reused_documents,
        parsed_documents: sources.len() - reused_documents,
        ..Report::default()
    };
    start(BuildPhase::Materialize);
    let (pack, stats) = materialize_with_base(
        input,
        profile,
        rules,
        &mut start,
        Some((previous, &mut report)),
    )?;
    Ok((pack, stats, report))
}"##,
    );
    fixed(
        file,
        "attempt",
        r##"{
    let meta = base.metadata();
    let fingerprint = Sha256::new()
        .chain_update(meta.source_tree_digest.as_bytes())
        .chain_update(recipe)
        .finalize();
    if format!("{fingerprint:x}") != meta.semantic_fingerprint {
        report.mode = Mode::FullAfterRecipeChange;
        report.rederived_rules = program.len();
        return Ok(None);
    }
    ensure!(
        rule_contract::accepts(program),
        "RULE_INVALID: inconsistent encoded rule program"
    );
    let changes = changes(base, dictionary, quads)?;
    if !changes.removed_predicates.is_empty() {
        return rederive(changes, report, program, kind, quads);
    }
    report.retained_inferred = changes.retained.len();
    report.initial_delta = changes.added.len();
    report.mode = if changes.added.is_empty() {
        Mode::UnchangedClosure
    } else {
        Mode::Insertions
    };
    Ok(Some(resume(program, kind, seed, changes)?))
}"##,
    );
    fixed(
        file,
        "rederive",
        r##"{
    report.mode = Mode::FullAfterRemoval;
    report.rederived_rules = program.len();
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
    let active: Vec<_> = program
        .iter()
        .filter(|rule| matches!(rule.head[2], Cell::Fixed(p) if affected.contains(&p)))
        .cloned()
        .collect();
    if active.len() == program.len() {
        return Ok(None);
    }
    let mut retained = changes.retained;
    retained.retain(|q| !affected.contains(&q[2]));
    report.mode = Mode::PartialRederivation;
    report.retained_inferred = retained.len();
    report.rederived_rules = active.len();
    if active.is_empty() {
        return Ok(Some(Completed {
            status: join::Status::Done,
            inferred: retained,
            rounds: 0,
            evaluations: 0,
        }));
    }
    let mut seed = rule_seed(&active, kind.len(), quads).into_owned();
    seed.extend_from_slice(&retained);
    let (mut result, _) =
        saturation::checked::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(&active, kind, &seed)
            .context("RULE_INVALID: inconsistent encoded rule program")?;
    result.inferred.extend(retained);
    Ok(Some(result))
}"##,
    );

    let b = body(file, "changes");
    let s = Sites::new(&b);
    emit(
        "mapped (old new sentinel : Nat)",
        s.lambda(parse_quote!(old.into_iter().zip(q)), "all"),
        &[
            (parse_quote!(a), "old"),
            (parse_quote!(b), "new"),
            (parse_quote!(DEFAULT_GRAPH), "sentinel"),
        ],
    );
    let b = body(file, "resume");
    let s = Sites::new(&b);
    emit(
        "delta (known : Bool)",
        s.condition(parse_quote!({
            delta.insert_with(q, plan);
        })),
        &[(parse_quote!(known.contains(&q)), "known")],
    );
    fixed(
        file,
        "resume",
        r##"{
    let mut result = Completed {
        status: join::Status::Done,
        inferred: changes.retained,
        rounds: 0,
        evaluations: 0,
    };
    if changes.added.is_empty() || program.is_empty() {
        return Ok(result);
    }
    let plan = index_plan::for_program(program);
    let full = plan == index_plan::Plan::full();
    let (mut known, mut all) = if full {
        frontier::seed::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(seed)
    } else {
        frontier::seed_with(seed, plan)
    };
    let mut delta = relation::IndexedRelation::<HashMap<_, _>, HashMap<_, _>>::new();
    for q in changes.added {
        if known.contains(&q) {
            delta.insert_with(q, plan);
        }
    }
    if delta.len() == 0 {
        return Ok(result);
    }
    for &q in &result.inferred {
        known.insert(q);
        if full {
            all.insert(q);
        } else {
            all.insert_with(q, plan);
        }
    }
    loop {
        result.rounds = result.rounds.saturating_add(1);
        let mut output = HashSet::new();
        rule_status(saturation::round(
            program,
            &all,
            &delta,
            kind,
            &mut output,
            &mut result.evaluations,
        ))?;
        let next = if full {
            frontier::advance(&mut known, &mut all, &mut result.inferred, output)
        } else {
            frontier::advance_with(&mut known, &mut all, &mut result.inferred, output, plan)
        };
        let Some(next) = next else {
            break;
        };
        delta = next;
    }
    Ok(result)
}"##,
    );
    fixed(
        file,
        "changes",
        r##"{
    // Both Pack dictionaries have unique, lexically sorted terms. Advance
    // monotonically, leaving a missing term at the default-graph sentinel.
    let mut cursor = 0;
    let mut mapping = Vec::with_capacity(base.terms().len());
    for term in base.terms() {
        while dictionary.get(cursor).is_some_and(|word| word < term) {
            cursor += 1;
        }
        mapping.push(if dictionary.get(cursor) == Some(term) {
            cursor as u32
        } else {
            DEFAULT_GRAPH
        });
    }
    let mut added: HashSet<_> = quads.iter().copied().collect();
    let mut retained = Vec::new();
    let mut removed_predicates = HashSet::new();
    let mut promoted_predicates = HashSet::new();
    for row in 0..base.quad_count() {
        let old = base.quad(row).context("missing previous quad")?;
        let q = remap_quad(old, &mapping, DEFAULT_GRAPH);
        let present = old
            .into_iter()
            .zip(q)
            .all(|(a, b)| a == DEFAULT_GRAPH || b != DEFAULT_GRAPH);
        if present && added.remove(&q) {
            if !base.is_asserted(row) {
                promoted_predicates.insert(q[2]);
            }
            continue;
        }
        if base.is_asserted(row) {
            removed_predicates.insert(q[2]);
        } else if present {
            retained.push(q);
        }
    }
    Ok(Changes {
        added,
        retained,
        removed_predicates,
        promoted_predicates,
    })
}"##,
    );

    let file = "crates/compiler/src/v4/reuse.rs";
    fixed(
        file,
        "restore",
        r##"{
    let first = input.quads.len();
    let mut old = vec![DEFAULT_GRAPH; base.terms().len()];
    for row in 0..base.quad_count() {
        if !base.is_asserted(row) {
            continue;
        }
        for &doc in base.sources(row).context("missing assertion sources")? {
            if hits.get(doc as usize) == Some(&true) {
                ensure!(
                    input.quads.len() < u32::MAX as usize - 1,
                    "Pack v4 row ID space exhausted"
                );
                let quad = base.quad(row).context("missing asserted quad")?;
                for id in quad {
                    if id != DEFAULT_GRAPH {
                        old[id as usize] = 0;
                    }
                }
                input.quads.push(quad);
                input.source_ids.push(doc);
            }
        }
    }
    if input.quads.len() == first {
        return Ok(());
    }
    let mut fresh = Vec::with_capacity(input.terms.len());
    let mut added = std::mem::take(&mut input.terms)
        .into_iter()
        .zip(std::mem::take(&mut input.kind))
        .peekable();
    let mut append = |word: String, kind: u8| -> Result<u32> {
        ensure!(
            input.terms.len() < u32::MAX as usize - 1,
            "Pack v4 term ID space exhausted"
        );
        let id = input.terms.len() as u32;
        input.terms.push(word);
        input.kind.push(kind);
        Ok(id)
    };
    for (word, id) in base.terms().iter().zip(&mut old) {
        if *id == DEFAULT_GRAPH {
            continue;
        }
        while let Some((text, kind)) = added.next_if(|(next, _)| next < word) {
            fresh.push(append(text, kind)?);
        }
        if let Some((text, kind)) = added.next_if(|(next, _)| next == word) {
            *id = append(text, kind)?;
            fresh.push(*id);
        } else {
            // Restore only canonical asserted terms from the trusted Pack.
            // Preserve the parser for quoted triples and unusual spellings.
            let kind = match word.as_bytes() {
                [b'<', second, ..] if *second != b'<' => b'I',
                [b'_', b':', ..] => b'B',
                [b'"', ..] => b'L',
                _ => term_kind(&word.parse::<Term>()?),
            };
            *id = append(word.clone(), kind)?;
        }
    }
    for (text, kind) in added {
        fresh.push(append(text, kind)?);
    }
    let (changed, saved) = input.quads.split_at_mut(first);
    for (rows, mapping) in [(changed, fresh), (saved, old)] {
        for row in rows {
            *row = term_remap::remap_quad(*row, &mapping, DEFAULT_GRAPH);
        }
    }
    Ok(())
}"##,
    );

    println!("def restore (asserted hit : Bool) := asserted && hit");
}
