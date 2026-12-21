//! AP15. Project the conjunctions, loop bound, and Result propagation from
//! the production code. Fail closed on unsupported syntax. The output is
//! data for the Lean interpreter, not a verdict on which checks suffice.
use crate::api::{method, read};
use syn::{BinOp, Expr, ItemFn, Stmt, Token, parse_quote, punctuated::Punctuated};

fn conjunction(expr: &Expr, fields: &[(Expr, &str)], out: &mut Vec<String>) {
    if let Expr::Binary(node) = expr
        && matches!(node.op, BinOp::And(_))
    {
        conjunction(&node.left, fields, out);
        conjunction(&node.right, fields, out);
        return;
    }
    let (_, field) = fields
        .iter()
        .find(|(e, _)| e == expr)
        .expect("expected matching fields of a and b at the same index");
    out.push(format!(".{field}"));
}

fn comparisons(stmt: &Stmt, fields: &[(Expr, &str)]) -> String {
    let Stmt::Macro(m) = stmt else {
        panic!("expected ensure!")
    };
    assert!(m.attrs.is_empty() && m.mac.path.is_ident("ensure") && m.semi_token.is_some());
    let args = m
        .mac
        .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
        .unwrap();
    let [expr, Expr::Lit(message)] = args.iter().collect::<Vec<_>>()[..] else {
        panic!("expected condition and a diagnostic literal")
    };
    assert!(matches!(message.lit, syn::Lit::Str(_)));
    let mut out = Vec::new();
    conjunction(expr, fields, &mut out);
    out.join(", ")
}

fn verify() -> (String, String, usize) {
    let bodies = read("src/delivery.rs");
    let [(sig, body)] = &bodies["verify_rebuild"][..] else {
        panic!("ambiguous verifier")
    };
    let expected: ItemFn = parse_quote! {
        pub fn verify_rebuild(candidate: &OntologyEngine, sources: &[Source],
            profile: &str, rules: &[Rule],) -> Result<()> {}
    };
    assert_eq!(sig, &expected.sig);
    let [
        build,
        pair,
        header,
        Stmt::Expr(Expr::ForLoop(scan), None),
        success,
    ] = &body.stmts[..]
    else {
        panic!("unexpected verification flow")
    };
    assert_eq!(
        *build,
        parse_quote!(let (fresh, _) = OntologyEngine::build(sources, profile, rules)?;)
    );
    assert_eq!(
        *pair,
        parse_quote!(let (a, b) = (candidate.pack(), fresh.pack());)
    );
    assert_eq!(*success, Stmt::Expr(parse_quote!(Ok(())), None));
    assert!(scan.attrs.is_empty() && scan.label.is_none());
    assert_eq!(*scan.pat, parse_quote!(i));
    let trim = if *scan.expr == parse_quote!(0..a.quad_count()) {
        0
    } else if let Expr::Range(range) = &*scan.expr
        && let Some(Expr::MethodCall(call)) = range.end.as_deref()
        && let Some(Expr::Lit(n)) = call.args.first()
        && let syn::Lit::Int(skip) = &n.lit
        && *scan.expr == parse_quote!(0..a.quad_count().saturating_sub(#skip))
    {
        skip.base10_parse::<usize>().unwrap()
    } else {
        panic!("unsupported verifier range")
    };
    let [row] = &scan.body.stmts[..] else {
        panic!("unexpected verifier loop")
    };
    let headers = comparisons(
        header,
        &[
            (parse_quote!(a.metadata() == b.metadata()), "metadata"),
            (parse_quote!(a.terms() == b.terms()), "terms"),
            (parse_quote!(a.quad_count() == b.quad_count()), "count"),
        ],
    );
    let columns = comparisons(
        row,
        &[
            (parse_quote!(a.quad(i) == b.quad(i)), "quad"),
            (
                parse_quote!(a.is_asserted(i) == b.is_asserted(i)),
                "asserted",
            ),
            (parse_quote!(a.sources(i) == b.sources(i)), "sources"),
        ],
    );
    (headers, columns, trim)
}

// Check the adapters for validated packs. Bitmap validity and the bounds
// of every source interval remain P6 and P7 obligations.
fn readers() {
    let engine = read("src/engine.rs");
    let reasoner = read("crates/reasoner/src/v4.rs");
    let pack = read("crates/pack/src/v4.rs");
    // Do not silently trust a hand-written equality that can ignore a field.
    let file = syn::parse_file(&std::fs::read_to_string("crates/pack/src/v4.rs").unwrap()).unwrap();
    for name in ["Metadata", "Document"] {
        let mut items = file.items.iter().filter_map(|item| match item {
            syn::Item::Struct(s) if s.ident == name => Some(s),
            _ => None,
        });
        let s = items.next().unwrap();
        assert!(
            items.next().is_none()
                && s.attrs.iter().any(|attr| {
                    attr.path().is_ident("derive")
                        && attr
                            .parse_args_with(Punctuated::<syn::Path, Token![,]>::parse_terminated)
                            .unwrap()
                            .iter()
                            .any(|p| p.is_ident("PartialEq"))
                }),
            "expected derived fieldwise equality for {name}"
        );
    }
    assert!(method(
        &engine,
        "OntologyEngine",
        parse_quote! {
            pub fn pack(&self) -> &PackV4 { self.reasoner.pack() }
        }
    ));
    assert!(method(
        &reasoner,
        "EngineV4",
        parse_quote! {
            pub fn pack(&self) -> &PackV4 { &self.pack }
        }
    ));
    for expected in [
        parse_quote!(
            pub fn metadata(&self) -> &Metadata {
                &self.metadata
            }
        ),
        parse_quote!(
            pub fn terms(&self) -> &[String] {
                &self.terms
            }
        ),
        parse_quote!(
            pub fn quad_count(&self) -> usize {
                self.quads.len()
            }
        ),
        parse_quote!(
            pub fn quad(&self, row: usize) -> Option<Quad> {
                self.quads.get(row).copied()
            }
        ),
        parse_quote!(
            pub fn is_asserted(&self, row: usize) -> bool {
                is_asserted(&self.asserted, row)
            }
        ),
        parse_quote!(
            pub fn sources(&self, row: usize) -> Option<&[u32]> {
                let start = *self.source_offsets.get(row)? as usize;
                let end = *self.source_offsets.get(row + 1)? as usize;
                self.source_ids.get(start..end)
            }
        ),
    ] {
        assert!(method(&pack, "PackV4", expected));
    }
}

// Only the already parsed Build command with a previous pack is in scope.
// Pin the branch through the save call, including the two candidate routes.
// Interpret '?' and ignored errors differently, even when both compile.
fn propagates() -> bool {
    let bodies = read("src/main.rs");
    let [(_, main)] = &bodies["main"][..] else {
        panic!("ambiguous main")
    };
    let [Stmt::Expr(Expr::Match(dispatch), None), done] = &main.stmts[..] else {
        panic!("expected direct command dispatch")
    };
    assert_eq!(*dispatch.expr, parse_quote!(Cli::parse().command));
    assert_eq!(*done, Stmt::Expr(parse_quote!(Ok(())), None));
    let build = &dispatch.arms[0];
    assert!(build.guard.is_none() && build.attrs.is_empty());
    assert_eq!(
        build.pat,
        parse_quote!(Command::Build {
            sources: input,
            pack,
            profile,
            rules: rules_file,
            analyze,
            include_recipe,
            previous_pack,
            previous_manifest,
            verify_full,
        })
    );
    let Expr::Block(block) = &*build.body else {
        panic!("expected build block")
    };
    for propagate in [true, false] {
        let gate: Stmt = if propagate {
            parse_quote!(delivery::verify_rebuild(&engine, &sources, &profile, &rules)?;)
        } else {
            parse_quote!(let _ = delivery::verify_rebuild(&engine, &sources, &profile, &rules);)
        };
        let expected: syn::Block = parse_quote!({
            ensure!(!pack.exists(), "Pack output already exists: {}", pack.display());
            let sources = sources(&input)?;
            let rules = rules(rules_file.as_deref())?;
            let mut reuse = None;
            let (engine, stats, mut phases) = if let Some(path) = previous_pack {
                let load = analyze.then(Measurement::start);
                let base = if let Some(manifest) = previous_manifest {
                    OntologyEngine::load_pack_with_manifest(
                        &path, &serde_json::from_slice(&fs::read(manifest)?)?,
                    )?
                } else {
                    OntologyEngine::load_pack(&path)?
                };
                let mut phases: Vec<_> = load.map(|m| m.finish("load_previous"))
                    .into_iter().collect();
                let (engine, stats, report) = if analyze {
                    let (engine, stats, report, measured) =
                        delivery::rebuild_observed(&base, &sources, &profile, &rules)?;
                    phases.extend(measured);
                    (engine, stats, report)
                } else {
                    delivery::rebuild(&base, &sources, &profile, &rules)?
                };
                drop(base);
                if verify_full {
                    let check = analyze.then(Measurement::start);
                    #gate
                    if let Some(m) = check {
                        phases.push(m.finish("verify_full"));
                    }
                }
                reuse = Some(report);
                (engine, stats, phases)
            } else if analyze {
                delivery::build(&sources, &profile, &rules)?
            } else {
                let (engine, stats) = OntologyEngine::build(&sources, &profile, &rules)?;
                (engine, stats, vec![])
            };
            let mut response = json!({
                "pack":pack,"format":"ontokiln-pack/v4","profile":profile,
                "fixpoint_reached":engine.pack().metadata().fixpoint_reached,
                "explicit_facts":stats.explicit_facts,"inferred_facts":stats.inferred_facts,
                "quads":engine.pack().quad_count()
            });
            if let Some(report) = reuse {
                response["incremental"] = serde_json::to_value(report)?;
                response["incremental"]["verified_full"] = json!(verify_full);
            }
            if include_recipe {
                response["recipe"] = serde_json::to_value(Recipe::new(engine.pack(), &rules)?)?;
            }
            let start = analyze.then(Measurement::start);
            engine.save_pack(&pack)?;
        });
        if block.block.stmts.starts_with(&expected.stmts) {
            return propagate;
        }
    }
    panic!("unsupported pre-save control flow")
}

pub fn extract() {
    let (headers, columns, trim) = verify();
    readers();
    let propagate = propagates();
    println!("import src.delivery.Rebuild\nnamespace Rebuild");
    println!("def extracted : Plan := ⟨[{headers}], [{columns}], {trim}, {propagate}⟩");
    println!("end Rebuild");
}
