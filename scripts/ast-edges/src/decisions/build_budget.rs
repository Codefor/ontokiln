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
    Sites::new(&normalize).sequence(parse_quote!({
        if CHECKED && index.is_multiple_of(NORMALIZE_CHECK_ROWS) {
            check()?;
        }
        words.push(source_ids::Word {
            text: term.to_string(), document, local, tag: term_kind(&term),
        });
    }));
    Sites::new(&normalize).sequence(parse_quote!({
        if CHECKED && index.is_multiple_of(NORMALIZE_CHECK_ROWS) {
            check()?;
        }
        *quad = term_remap::remap_quad(*quad, mapping, DEFAULT_GRAPH);
    }));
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
        index_build::secondary(&quads, terms.len(), &spo, &mut osp, &mut pos);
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
        drop((seed, program, kind, dictionary));
        start(BuildPhase::Pack);
        if CHECKED { check()?; }
        let mut rows = source_statements(quads, input.source_offsets, input.source_ids, inferred_facts,)?;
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
    println!("def proceedToPack (closed live : Bool) : Bool := closed && live");
    println!("def deliverBuild (complete live : Bool) : Bool := complete && live");
}
