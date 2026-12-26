//! The bounded build shares the ordinary materializer and sorted Pack builder.
//! Check the entry points and the error-propagating fences around those calls.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let compiler = "crates/compiler/src/v4.rs";
    let pack = "crates/pack/src/v4.rs";
    let materializer = "crates/compiler/src/v4_materialize.rs";
    let engine = "src/engine/controlled.rs";
    for (path, name, out) in [
        (compiler, "NORMALIZE_CHECK_ROWS", "normalizeWindow : Nat"),
        (pack, "COMPACT_CHECK_ROWS", "compactWindow : Nat"),
        (compiler, "SOURCE_SORT_ROWS", "sourceSortWindow : Nat"),
    ] {
        let parsed = syn::parse_file(&std::fs::read_to_string(path).unwrap()).unwrap();
        let width = unique(parsed.items.iter().filter_map(|item| match item {
            syn::Item::Const(c) if c.ident == name => Some(&*c.expr),
            _ => None,
        }), "build window");
        emit(out, width, &[]);
    }
    fixed(compiler, "PreparedSources::build_checked", r#"{
        check()?;
        self.append_sources::<true>(additional_sources, check)?;
        let input = compile_parsed_with::<true>(self.parsed_sources, check)?;
        check()?;
        crate::v4_materialize::materialize_compiled_checked(input, profile, rules, check)
    }"#);
    let normalize = body(compiler, "compile_parsed_with");
    let normalize_sites = Sites::new(&normalize);
    normalize_sites.sequence(parse_quote!({
        let mut words = Vec::new();
        let document_count = parsed_sources.len();
    }));
    normalize_sites.sequence(parse_quote!({
        if CHECKED {
            check()?;
        }
        let terms = std::mem::take(&mut parsed.terms);
        reserve_source_words(&mut words, document_count, terms.len());
        mappings.push(vec![DEFAULT_GRAPH; terms.len()]);
    }));
    normalize_sites.sequence(parse_quote!({
        if CHECKED && index.is_multiple_of(NORMALIZE_CHECK_ROWS) {
            check()?;
        }
        let (text, tag) = source_spelling(term);
        words.push(source_ids::Word {
            text, document, local, tag,
        });
    }));
    let reserve = body(compiler, "reserve_source_words");
    let Expr::If(gate) = tail(&reserve) else { panic!("expected word reservation gate"); };
    assert!(gate.else_branch.is_none());
    assert_eq!(gate.then_branch, parse_quote!({ let _ = words.try_reserve_exact(term_count); }));
    emit("reserveSourceWords (documents : Nat) : Bool", &gate.cond, &[
        (parse_quote!(document_count), "documents"),
    ]);
    let spelling = body(compiler, "source_spelling");
    let Expr::Match(route) = tail(&spelling) else { panic!("expected source term match"); };
    let Expr::Block(named) = &*route.arms[0].body else { panic!("expected IRI spelling block"); };
    let marker = |block: &Block, index: usize, slot: usize| {
        let Stmt::Expr(Expr::MethodCall(call), Some(_)) = &block.stmts[index] else {
            panic!("expected term framing call");
        };
        let Expr::Lit(literal) = &call.args[slot] else { panic!("expected term delimiter"); };
        let Lit::Char(ch) = &literal.lit else { panic!("expected ASCII term delimiter"); };
        ch.clone()
    };
    let open = marker(&named.block, 2, 1);
    let close = marker(&named.block, 3, 0);
    let literal = &route.arms[1];
    let Expr::Block(text) = &*literal.body else { panic!("expected literal spelling block"); };
    let quote_open = marker(&text.block, 2, 1);
    let quote_close = marker(&text.block, 3, 0);
    let (_, literal_guard) = literal.guard.as_ref().expect("expected literal guard");
    let expected: Block = parse_quote!({
        match term {
            Term::NamedNode(node) => {
                let mut iri = node.into_string();
                iri.reserve_exact(2);
                iri.insert(0, #open);
                iri.push(#close);
                (iri, b'I')
            }
            Term::Literal(literal) if #literal_guard => {
                let (mut text, _, _, _) = literal.destruct();
                text.reserve_exact(2);
                text.insert(0, #quote_open);
                text.push(#quote_close);
                (text, b'L')
            }
            other => (other.to_string(), term_kind(&other)),
        }
    });
    assert_eq!(spelling, expected, "review source_spelling");
    println!("def sourceIri (iri : String) : String := {} ++ iri ++ {}",
        quoted(&open.value().to_string()), quoted(&close.value().to_string()));
    emit("sourceLiteralUse (stringType : Bool) (width : Nat) (raw : Bool) : Bool", literal_guard, &[
        (parse_quote!(literal.datatype() == oxrdf::vocab::xsd::STRING), "stringType"),
        (parse_quote!(literal.value().len()), "width"),
        (parse_quote!(literal.value().bytes().all(unescaped_ascii)), "raw"),
    ]);
    emit("sourceLiteralByte (byte : Nat) : Bool", tail(&body(compiler, "unescaped_ascii")), &[
        (parse_quote!(byte), "byte"),
        (parse_quote!(byte.is_ascii()), "decide (byte < 128)"),
        (parse_quote!(byte.is_ascii_control()), "decide (byte < 32 ∨ byte = 127)"),
    ]);
    println!("def sourceLiteral (value : String) : String := String.singleton (Char.ofNat {}) ++ value ++ String.singleton (Char.ofNat {})",
        quote_open.value() as u32, quote_close.value() as u32);
    normalize_sites.sequence(parse_quote!({
        if CHECKED && index.is_multiple_of(NORMALIZE_CHECK_ROWS) {
            check()?;
        }
        *quad = term_remap::remap_quad(*quad, mapping, DEFAULT_GRAPH);
    }));
    fixed(compiler, "CompiledSources::into_pack_checked", r#"{
        let rows = source_statements_checked(
            self.quads, self.source_offsets, self.source_ids, Vec::new(), check,
        )?;
        PackV4::from_sorted_statements_checked(self.terms, rows, self.metadata, check)
    }"#);
    fixed(compiler, "trim_sort_input", r#"{
        let len = quads.len();
        if (previous > original / 2 && len <= original / 2)
            || (previous > original / 4 && len <= original / 4)
            || (previous > 0 && len == 0)
        {
            quads.shrink_to_fit();
        }
    }"#);
    fixed(compiler, "source_statements_checked", r#"{
        let mut quads = quads;
        let mut inferred = inferred;
        let asserted = quads.len();
        let derived = inferred.len();
        let count = source_row_count(asserted, derived)?;
        let mut left = count;
        let mut runs = Vec::new();
        let mut heads = BinaryHeap::new();
        while left > 0 {
            check()?;
            let limit = left.min(SOURCE_SORT_ROWS);
            let mut run = Vec::with_capacity(limit);
            let end = quads.len();
            let start = end.saturating_sub(limit);
            run.extend(
                quads
                    .drain(start..)
                    .enumerate()
                    .map(|(offset, quad)| (quad, (start + offset) as u32)),
            );
            trim_sort_input(&mut quads, asserted, end);
            let end = inferred.len();
            let start = end - (limit - run.len());
            run.extend(inferred.drain(start..).map(|quad| (quad, u32::MAX)));
            trim_sort_input(&mut inferred, derived, end);
            run.sort_unstable_by_key(|&(quad, _)| quad);
            let mut run = run.into_iter();
            let (quad, row) = run.next().expect("nonempty source run");
            heads.push(Reverse((quad, runs.len(), row)));
            runs.push(run);
            left -= limit;
        }
        check()?;
        Ok((0..count).map(move |_| {
            let mut head = heads.peek_mut().expect("one occurrence per sorted position");
            let Reverse((quad, index, row)) = *head;
            if let Some((next, occurrence)) = runs[index].next() {
                *head = Reverse((next, index, occurrence));
            } else {
                PeekMut::pop(head);
                runs[index] = Vec::new().into_iter();
            }
            source_statement(quad, row, &offsets, &ids)
        }))
    }"#);
    fixed(pack, "PackV4::from_sorted_statements_checked", r#"{
        Self::from_sorted_statements_with::<true>(terms, statements, metadata, check)
    }"#);
    let compact = body(pack, "PackV4::from_sorted_statements_with");
    Sites::new(&compact).sequence(parse_quote!({
        let mut status = Ok(());
        let mut scanned = 0usize;
        let checked = statements.map_while(|statement| {
            if CHECKED && scanned.is_multiple_of(COMPACT_CHECK_ROWS) {
                status = check();
                if status.is_err() { return None; }
            }
            scanned += 1;
            status = validate(&statement);
            status.is_ok().then_some(statement)
        });
    }));
    Sites::new(&compact).sequence(parse_quote!({
        if CHECKED { check()?; }
        let asserted = bitmap::build(&flags);
        drop(flags);
        let mut spo = sequence(count)?;
        let mut pos = spo.clone();
        let mut osp = spo.clone();
        index_build::primary::<CHECKED>(&quads, terms.len(), &mut spo, &mut pos, &mut osp, check)?;
        if CHECKED { check()?; }
        index_build::secondary::<CHECKED>(&quads, terms.len(), &spo, &mut osp, &mut pos, check)?;
        if CHECKED { check()?; }
    }));
    fixed(materializer, "materialize_compiled_checked", r#"{
        materialize_inner::<true>(input, profile, user_rules, &mut |_| {}, None, check)
    }"#);
    let material = body(materializer, "materialize_inner");
    Sites::new(&material).sequence(parse_quote!({
        rule_status(result.status)?;
        let inferred = result.inferred;
        let inferred_facts = inferred.len();
        drop((seed, program, kind));
        start(BuildPhase::Pack);
        if CHECKED { check()?; }
        let mut metadata = input.metadata;
    }));
    fixed(engine, "build", r#"{
        build_in_scope(options, |check| {
            let prepared = compiler::prepare_sources_checked(sources, check)?;
            prepared.build_checked(&[], profile, rules, check)
        })
    }"#);
    fixed(engine, "build_prepared", r#"{
        build_in_scope(options, |check| {
            prepared.build_checked(additional_sources, profile, rules, check)
        })
    }"#);
    fixed(engine, "check_source_request", r#"{
        if options.cancellation.is_cancelled() {
            return Err(SourceStopped(Status::Cancelled).into());
        }
        if options.timeout.is_some_and(|limit| start.elapsed() >= limit) {
            return Err(SourceStopped(Status::TimedOut).into());
        }
        Ok(())
    }"#);
    fixed(engine, "build_in_scope", r##"{
        let start = Instant::now();
        let check = || check_source_request(start, options);
        let outcome = compile(&check).and_then(|pack| {
            check()?;
            let built = publication::built(Ok(pack))?;
            check()?;
            Ok(built)
        });
        let (built, status, error) = match outcome {
            Ok(built) => (Some(built), Status::Complete, None),
            Err(error) => match error.downcast_ref::<SourceStopped>() {
                Some(stop) => (None, stop.0, None),
                None => (None, Status::Failed, Some(format!("{error:#}"))),
            },
        };
        BuildResponse {
            built, status, elapsed_ms: start.elapsed().as_secs_f64() * 1000., error,
        }
    }"##);
    println!("def normalizeDue (completed : Nat) : Bool := decide (completed % normalizeWindow = 0)");
    println!("def compactDue (completed : Nat) : Bool := decide (completed % compactWindow = 0)");
    println!("def sourceSortRows (left : Nat) : Nat := min left sourceSortWindow");
    println!("def sourceRunStart (rows limit : Nat) : Nat := rows - limit");
    println!("def inferredRunStart (rows limit asserted : Nat) : Nat := rows - (limit - asserted)");
    println!("def startsSourceRun (left : Nat) (live : Bool) : Bool := decide (left > 0) && live");
    println!("def proceedToPack (closed live : Bool) : Bool := closed && live");
    println!("def deliverBuild (complete live : Bool) : Bool := complete && live");
}
