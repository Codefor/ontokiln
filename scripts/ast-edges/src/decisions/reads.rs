use super::*;

pub(super) fn extract() {
    let b = body("src/query.rs", "Token::keyword");
    emit(
        "keyword (fromWord serviceWord : Bool)",
        tail(&b),
        &[
            (
                parse_quote!(self.word.eq_ignore_ascii_case("FROM")),
                "fromWord",
            ),
            (
                parse_quote!(self.word.eq_ignore_ascii_case("SERVICE")),
                "serviceWord",
            ),
        ],
    );
    let b = body("src/query.rs", "local");
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        if !request::local_tokens(text, &tokens(text)) {
            let expanded = parsed.to_string();
            ensure!(
                request::local_tokens(expanded.as_str(), &tokens(&expanded)),
                "external query I/O is disabled"
            );
        }
    }));
    assert_eq!(
        *s.ensure("{message}"),
        parse_quote!(request::accepted(mode, kind, parsed.dataset().is_some()))
    );
    let req = "src/query/request.rs";
    assert_eq!(
        body(req, "accepted"),
        parse_quote!({
            if dataset {
                return false;
            }
            match kind {
                Kind::Select => true,
                Kind::Ask => matches!(mode, Mode::Public),
                Kind::Construct => matches!(mode, Mode::Derived),
                Kind::Describe => false,
            }
        })
    );
    let b = body(req, "local_tokens");
    let s = Sites::new(&b);
    emit(
        "rejectToken (fromWord serviceWord qualified : Bool)",
        s.condition(parse_quote!({
            return false;
        })),
        &[
            (
                parse_quote!(token.keyword()),
                "keyword fromWord serviceWord",
            ),
            (parse_quote!(token.qualified(source)), "qualified"),
        ],
    );
    println!(
        "def localRead (sel ask dataset raw expanded : Bool) :=
  (!dataset && (sel || ask)) && (!raw || !expanded)"
    );
    integer();
    tables();

    let b = body("src/engine.rs", "OntologyEngine::derive_overlay");
    let s = Sites::new(&b);
    emit(
        "allowDerived (reserved : Option Nat) (subject predicate object : Nat)",
        s.ensure("derived facts may not write the reserved input predicate"),
        &[
            (parse_quote!(reserved), "reserved"),
            (parse_quote!(Some(&fact[0])), "some subject"),
            (parse_quote!(Some(&fact[1])), "some predicate"),
            (parse_quote!(Some(&fact[2])), "some object"),
        ],
    );
    emit(
        "assetLimit (n : Nat)",
        s.ensure("INVALID_REQUEST|at most 32 derived queries are allowed"),
        &[(parse_quote!(derived_queries.len()), "n")],
    );
    let b = body("src/shacl.rs", "validate_data");
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        let logical_lists = ["and", "or", "xone"].map(|p| iri(&format!("{SH}{p}")));
        let disjoint = iri(&format!("{SH}qualifiedValueShapesDisjoint"));
        let property_link = iri(&format!("{SH}property"));
        let qualified = iri(&format!("{SH}qualifiedValueShape"));
    }));
    emit(
        "followSibling (predicate disjoint : Nat) (value : String)",
        s.condition(parse_quote!({
            for parent in shapes.subjects(&property_link, &node) {
                for prop in shapes.object_terms(&parent, &property_link) {
                    for child in shapes.object_terms(prop, &qualified) {
                        if reachable.insert(child.to_owned()) {
                            pending.push(child.to_owned());
                        }
                    }
                }
            }
        })),
        &[
            (parse_quote!(t[1]), "predicate"),
            (parse_quote!(disjoint), "disjoint"),
            (parse_quote!(value(&t[2])), "value"),
        ],
    );
    provenance();
}

// The integer branches precede the fallback numeric coercions. Extract the
// operands from the arm selected by its syntax, never by the operator under test.
fn integer() {
    let b = body(
        "vendor/spareval/src/expression.rs",
        "build_expression_evaluator",
    );
    let s = Sites::new(&b);
    for (pat, name) in [
        (parse_quote!(Expression::Add(a, b)), "add"),
        (parse_quote!(Expression::Subtract(a, b)), "subtract"),
        (parse_quote!(Expression::Multiply(a, b)), "multiply"),
    ] {
        let arm = unique(
            s.exprs.iter().filter_map(|e| match e {
                Expr::Match(m) => m.arms.iter().find(|a| a.pat == pat),
                _ => None,
            }),
            name,
        );
        let Expr::Block(block) = &*arm.body else {
            panic!()
        };
        let branch = Sites::new(&block.block);
        let predicate: Expr =
            parse_quote!(let (Some(left),Some(right))=(integer_value(&left),integer_value(&right)));
        let conditional = unique(
            branch.exprs.iter().filter_map(|e| match e {
                Expr::If(x) if *x.cond == predicate => Some(x),
                _ => None,
            }),
            name,
        );
        let [Stmt::Expr(Expr::Return(ret), Some(_))] = &*conditional.then_branch.stmts else {
            panic!()
        };
        let Expr::Call(some) = ret.expr.as_deref().unwrap() else {
            panic!()
        };
        let Expr::Call(int) = &some.args[0] else {
            panic!()
        };
        assert!(*some.func == parse_quote!(Some) && *int.func == parse_quote!(integer_term));
        emit(
            &format!("{name} (left right : Int)"),
            &int.args[0],
            &[(parse_quote!(left), "left"), (parse_quote!(right), "right")],
        );
    }
}

fn tables() {
    let file = "crates/reasoner/src/parameters.rs";
    let b = body(file, "bind_tables");
    let s = Sites::new(&b);
    assert_eq!(
        *s.ensure("invalid VALUES table"),
        parse_quote!(policy::table_valid(
            table.variables.len(),
            table.variables.iter().collect::<BTreeSet<_>>().len(),
            declarations.insert(table.variables.clone()),
            &table.rows,
        ))
    );
    let b = body("crates/reasoner/src/parameters/policy.rs", "table_valid");
    let [
        Stmt::Expr(Expr::If(header), _),
        _,
        Stmt::Expr(Expr::While(rows), _),
        _,
    ] = &*b.stmts
    else {
        panic!()
    };
    let row = Sites::new(&rows.body);
    let stop: Block = parse_quote!({
        return false;
    });
    assert_eq!(header.then_branch, stop);
    emit(
        "badHeader (width distinct : Nat) (unique : Bool)",
        &header.cond,
        &[
            (parse_quote!(width), "width"),
            (parse_quote!(distinct), "distinct"),
            (parse_quote!(unique), "unique"),
        ],
    );
    emit(
        "badRow (width n : Nat)",
        row.condition(stop),
        &[
            (parse_quote!(width), "width"),
            (parse_quote!(rows[i].len()), "n"),
        ],
    );
    let b = body(file, "Slots::rows");
    let s = Sites::new(&b);
    let Expr::Block(block) = s.lambda(parse_quote!(self.tables.iter()), "find") else {
        panic!()
    };
    emit(
        "columns (table query : List String)",
        tail(&block.block),
        &[
            (
                parse_quote!(
                    t.variables
                        .iter()
                        .map(String::as_str)
                        .eq(names.iter().copied())
                ),
                "decide (table = query)",
            ),
            (
                parse_quote!(
                    t.variables
                        .iter()
                        .map(String::as_str)
                        .ne(names.iter().copied())
                ),
                "decide (table ≠ query)",
            ),
        ],
    );
    s.sequence(parse_quote!({
        *bindings = policy::fill(self, std::mem::take(bindings), table)?;
        Ok(())
    }));
    let b = body(
        "vendor/sparopt/src/optimizer.rs",
        "Optimizer::reorder_joins",
    );
    #[rustfmt::skip]
    Sites::new(&b).sequence(parse_quote!({
        let next = Self::reorder_joins(original_patterns[next_id].clone(), &output_types,);
        GraphPattern::lateral(output, next)
    }));
}

fn provenance() {
    let b = body("src/engine/provenance.rs", "matches");
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        let Some(object) = object else {
            return json!({"status":"no_value","quads":[]});
        };
        let Some(predicate) = predicate.filter(|p| p.starts_with('<')) else {
            return json!({"status":"no_direct_path","quads":[]});
        };
    }));
    let call = unique(
        s.exprs.iter().filter_map(|e| match e {
            Expr::ForLoop(f) => Some(&*f.expr),
            _ => None,
        }),
        "physical lookup",
    );
    let Expr::MethodCall(m) = call else { panic!() };
    assert!(
        *m.receiver == parse_quote!(pack)
            && m.method == "matching"
            && m.args.len() == 5
            && m.args[3] == parse_quote!(None)
            && m.args[4] == parse_quote!(View::Closure)
    );
    let fields = [
        (parse_quote!(Some(s)), "some s"),
        (parse_quote!(Some(p)), "some p"),
        (parse_quote!(Some(o)), "some o"),
        (parse_quote!(None), "none"),
    ];
    let tests = m
        .args
        .iter()
        .zip(["subject", "predicate", "object"])
        .map(|(e, n)| format!("(({} : Option Nat).all (· == {n}))", term(e, &fields)))
        .collect::<Vec<_>>();
    println!(
        "def sameEdge (s p o subject predicate object : Nat) := {}",
        tests.join(" && ")
    );
    s.sequence(parse_quote!({
        let graph_term=(graph!=DEFAULT_GRAPH).then(||pack.term(graph).expect("validated graph"));
        let documents=pack.sources(index).expect("validated row").iter()
            .map(|&n|reference(pack,n as usize,catalog)).collect::<Vec<_>>();
        quads.push(json!({"graph_term":graph_term,"asserted":pack.is_asserted(index),"documents":documents,}));
    }));
}
