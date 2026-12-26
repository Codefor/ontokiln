use super::*;

// Preserve rule order, the variable names, body atom order and filters.
// A build invocation with any non-literal nested expression is rejected.
fn literal(e: &Expr, s: &Sites<'_>) -> String {
    match e {
        Expr::Reference(r) => literal(&r.expr, s),
        Expr::Array(a) => format!(
            "[{}]",
            a.elems
                .iter()
                .map(|e| literal(e, s))
                .collect::<Vec<_>>()
                .join(",")
        ),
        Expr::Tuple(t) if t.elems.len() == 2 => {
            format!("({}, {})", literal(&t.elems[0], s), literal(&t.elems[1], s))
        }
        Expr::Path(p) => {
            let val = s.local(&p.path.get_ident().unwrap().to_string());
            assert!(matches!(val, Expr::Lit(_)));
            term(val, &[])
        }
        Expr::Lit(_) => term(e, &[]),
        _ => panic!("unexpected template"),
    }
}
pub(super) fn extract() {
    let file = "src/delivery.rs";
    fixed(
        file,
        "build",
        r##"{
    let mut meter = BuildMeter::new();
    let prepared = prepare_sources(sources)?;
    let (pack, stats) = prepared.build_observed(&[], profile, rules, |phase| meter.enter(phase))?;
    let (engine, phases) = meter.finish(pack)?;
    Ok((engine, stats, phases))
}"##,
    );
    fixed(
        file,
        "BuildMeter::finish",
        r##"{
        self.phases.push(self.start.finish(self.name));
        let init = Measurement::start();
        let engine = OntologyEngine::from_pack(pack)?;
        self.phases.push(init.finish("initialize"));
        Ok((engine, self.phases))
    }"##,
    );
    fixed(
        file,
        "rebuild",
        r##"{
    let (pack, stats, report) =
        incremental::rebuild(previous.pack(), sources, profile, rules, |_| {})?;
    Ok((OntologyEngine::from_pack(pack)?, stats, report))
}"##,
    );
    fixed(
        file,
        "rebuild_observed",
        r##"{
    let mut meter = BuildMeter::new();
    let (pack, stats, report) =
        incremental::rebuild(previous.pack(), sources, profile, rules, |phase| {
            meter.enter(phase)
        })?;
    let (engine, phases) = meter.finish(pack)?;
    Ok((engine, stats, report, phases))
}"##,
    );
    let file = "crates/compiler/src/v4.rs";
    fixed(
        file,
        "PreparedSources::build_observed",
        r##"{
        start(BuildPhase::Normalize);
        let input = self.normalize(additional_sources)?;
        start(BuildPhase::Materialize);
        crate::v4_materialize::materialize_compiled(input, profile, rules, &mut start)
    }"##,
    );
    let file = "crates/compiler/src/v4_materialize.rs";
    fixed(
        file,
        "build",
        r##"{
    Rule {
        rule_id: format!("rdfs-v1:{id}"),
        head: head.iter().map(|x| (*x).into()).collect(),
        body: body
            .iter()
            .map(|row| row.iter().map(|x| (*x).into()).collect())
            .collect(),
        filters: filters
            .iter()
            .map(|(op, var)| Filter {
                op: (*op).into(),
                var: (*var).into(),
            })
            .collect(),
    }
}"##,
    );
    fixed(
        file,
        "rule_status",
        r##"{
    match status {
        join::Status::Done => Ok(()),
        join::Status::UnboundFilter => bail!("unbound term-kind filter"),
        join::Status::UnboundHead => bail!("unbound rule head"),
        join::Status::DefaultInTerm => bail!("RULE_INVALID: DEFAULT only in graph position"),
        join::Status::InvalidKind => bail!("RULE_INVALID: derived quad has invalid RDF term kinds"),
    }
}"##,
    );

    let b = body(file, "profile_rules");
    let s = Sites::new(&b);
    let Expr::Macro(m) = s.local("rules") else {
        panic!()
    };
    assert!(m.mac.path.is_ident("vec"));
    let basic = m
        .mac
        .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
        .unwrap();
    let [
        _,
        Stmt::Expr(Expr::If(disabled), _),
        ..,
        Stmt::Expr(Expr::If(extra), _),
        Stmt::Expr(_, None),
    ] = &*b.stmts
    else {
        panic!()
    };
    assert_eq!(*disabled.cond, parse_quote!(!profile.starts_with("rdfs-")));
    assert_eq!(
        disabled.then_branch,
        parse_quote!({
            return Ok(vec![]);
        })
    );
    assert_eq!(*tail(&b), parse_quote!(Ok(rules)));
    assert!(disabled.else_branch.is_none() && extra.else_branch.is_none());
    emit(
        "extended (p : String)",
        &extra.cond,
        &[(parse_quote!(profile), "p")],
    );
    let [
        Stmt::Local(_),
        Stmt::Local(_),
        Stmt::Expr(Expr::MethodCall(c), Some(_)),
    ] = &*extra.then_branch.stmts
    else {
        panic!()
    };
    assert!(c.method == "extend" && *c.receiver == parse_quote!(rules) && c.args.len() == 1);
    let Expr::Array(more) = &c.args[0] else {
        panic!()
    };
    for (name, calls) in [("schema", &basic), ("inverse", &more.elems)] {
        let rows = calls
            .iter()
            .map(|e| {
                let Expr::Call(c) = e else { panic!() };
                assert!(*c.func == parse_quote!(build) && c.args.len() == 4);
                format!(
                    "({})",
                    c.args
                        .iter()
                        .map(|a| literal(a, &s))
                        .collect::<Vec<_>>()
                        .join(",")
                )
            })
            .collect::<Vec<_>>();
        println!(
            "def {name} : List (String × List String × List (List String) × List (String × String)) := [{}]",
            rows.join(",")
        );
    }
    let b = body(file, "property_chain_rules");
    let s = Sites::new(&b);
    emit(
        "cursor (blank unseen : Bool) (n : Nat)",
        s.ensure("RULE_INVALID: property-chain RDF list is cyclic or oversized"),
        &[
            (
                parse_quote!(term(cursor).is_some_and(|term| term.starts_with("_:"))),
                "blank",
            ),
            (parse_quote!(seen.insert(cursor)), "unseen"),
            (parse_quote!(chain.len()), "n"),
        ],
    );
    emit(
        "oneEdge (n : Nat)",
        s.ensure("RULE_INVALID: property chain requires exactly one asserted RDF list edge"),
        &[(parse_quote!(values.len()), "min n 2")],
    );
    let Expr::If(pair) = unique(
        s.exprs
            .iter()
            .filter(|e| matches!(e,Expr::If(i) if *i.cond==parse_quote!(*reversed)))
            .copied(),
        "chain direction",
    ) else {
        panic!()
    };
    let Expr::Block(other) = &*pair.else_branch.as_ref().unwrap().1 else {
        panic!()
    };
    let ends = |b: &Block| {
        let Expr::Tuple(t) = tail(b) else { panic!() };
        assert_eq!(t.elems.len(), 2);
        let args = [(parse_quote!(i), "i")];
        format!(
            "({}, {})",
            term(&t.elems[0], &args),
            term(&t.elems[1], &args)
        )
    };
    println!(
        "def endpoints (i : Nat) (rev : Bool) := if rev then {} else {}",
        ends(&pair.then_branch),
        ends(&other.block)
    );
    s.sequence(parse_quote!({
        let item = single(cursor, first)?;
        let successor = single(cursor, rest)?;
    }));
    s.sequence(parse_quote!({
        chain.push((property, reversed));
        cursor = successor;
    }));
    // The list arity is a projected operand, not a fixed part of the template.
    let arity =
        s.ensure("RULE_INVALID: property chain requires exactly one asserted RDF list edge");
    let expected: Block = parse_quote!({
        let term_id = |text: &str| {
            terms
                .binary_search_by(|word| word.as_str().cmp(text))
                .ok()
                .map(|id| id as u32)
        };
        let term = |id: u32| terms.get(id as usize).map(String::as_str);
        let chain_iri = "<http://www.w3.org/2002/07/owl#propertyChainAxiom>";
        let Some(chain_id) = term_id(chain_iri) else {
            return Ok(vec![]);
        };
        let nil = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#nil>";
        let first = term_id("<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>");
        let rest = term_id("<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>");
        let inverse = term_id("<http://www.w3.org/2002/07/owl#inverseOf>");
        let predicates: HashSet<_> = [Some(chain_id), first, rest, inverse]
            .into_iter()
            .flatten()
            .collect();
        let facts: BTreeSet<_> = quads
            .iter()
            .filter(|quad| predicates.contains(&quad[2]))
            .copied()
            .collect();
        let single = |subject: u32, predicate: Option<u32>| -> Result<u32> {
            let predicate = predicate.context("RULE_INVALID: missing RDF list predicate")?;
            let values: Vec<u32> = facts
                .range(
                    [DEFAULT_GRAPH, subject, predicate, 0]
                        ..=[DEFAULT_GRAPH, subject, predicate, u32::MAX],
                )
                .take(2)
                .map(|quad| quad[3])
                .collect();
            ensure!(
                #arity,
                "RULE_INVALID: property chain requires exactly one asserted RDF list edge"
            );
            Ok(values[0])
        };
        let mut generated = BTreeMap::new();
        for quad in facts.iter().filter(|quad| quad[2] == chain_id) {
            ensure!(
                quad[0] == DEFAULT_GRAPH,
                "UNSUPPORTED_RULE_PROFILE: property chains require the physical default graph"
            );
            let predicate = term(quad[1]).context("invalid property-chain predicate ID")?;
            ensure!(
                predicate.starts_with('<'),
                "RULE_INVALID: property-chain subject must be a named property"
            );
            let mut cursor = quad[3];
            let mut seen = HashSet::new();
            let mut chain = Vec::<(String, bool)>::new();
            while term(cursor) != Some(nil) {
                ensure!(
                    term(cursor).is_some_and(|term| term.starts_with("_:"))
                        && seen.insert(cursor)
                        && chain.len() < 16,
                    "RULE_INVALID: property-chain RDF list is cyclic or oversized"
                );
                let item = single(cursor, first)?;
                let successor = single(cursor, rest)?;
                let member = term(item).context("invalid property-chain member ID")?;
                let (property, reversed) = if member.starts_with('<') {
                    (member.to_owned(), false)
                } else if member.starts_with("_:") {
                    let target=single(item,inverse).map_err(|_| anyhow::anyhow!(
                    "UNSUPPORTED_RULE_PROFILE: inverse property-chain member needs one inverseOf"))?;
                    let property = term(target).context("inverse property target ID")?;
                    ensure!(
                        property.starts_with('<'),
                        "UNSUPPORTED_RULE_PROFILE: inverse property-chain member must name a property"
                    );
                    (property.to_owned(), true)
                } else {
                    bail!(
                        "UNSUPPORTED_RULE_PROFILE: chain member must be a named property or inverse"
                    );
                };
                chain.push((property, reversed));
                cursor = successor;
            }
            ensure!(!chain.is_empty(), "RULE_INVALID: empty property chain");
            let body: Vec<Vec<String>> = chain
                .iter()
                .enumerate()
                .map(|(i, (property, reversed))| {
                    let (s, o) = if *reversed { (i + 1, i) } else { (i, i + 1) };
                    vec![format!("?v{s}"), property.clone(), format!("?v{o}")]
                })
                .collect();
            let filters = chain
                .iter()
                .enumerate()
                .filter(|(_, (_, reversed))| *reversed)
                .map(|(i, _)| Filter {
                    op: "isResource".into(),
                    var: format!("?v{i}"),
                })
                .collect();
            let rule_id = format!(
                "owl-chain:{:x}",
                Sha256::digest(serde_json::to_vec(&(predicate.to_owned(), chain))?)
            );
            generated.insert(
                rule_id.clone(),
                Rule {
                    rule_id,
                    head: vec![
                        "?v0".into(),
                        predicate.to_owned(),
                        format!("?v{}", body.len()),
                    ],
                    body,
                    filters,
                },
            );
        }
        Ok(generated.into_values().collect())
    });
    assert_eq!(
        b, expected,
        "inspect member resolution, inverse filters and head generation"
    );
    fixed(file, "SortedVocabulary::id", r#"{
        let index = self
            .0
            .binary_search_by(|word| word.as_str().cmp(key))
            .ok()?;
        u32::try_from(index).ok()
    }"#);
    let b = body(file, "materialize_inner");
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        if profile == "no-rules-v1" {
            if input.metadata.profile_id != profile || !input.metadata.fixpoint_reached {
                input.metadata.profile_id = profile.into();
                input.metadata.fixpoint_reached = true;
                let recipe = serde_json::to_vec(&(profile, &rules))?;
                input.metadata.semantic_fingerprint = format!(
                    "{:x}",
                    Sha256::digest(
                        [input.metadata.source_tree_digest.as_bytes(), &recipe].concat()
                    )
                );
            }
            start(BuildPhase::Pack);
            if CHECKED { check()?; }
            let pack = if CHECKED {
                input.into_pack_checked(check)?
            } else {
                input.into_pack()?
            };
            let stats = Materialization {
                explicit_facts: pack.quad_count(),
                ..Materialization::default()
            };
            return Ok((pack, stats));
        }
    }));
    s.sequence(
        syn::parse_str::<Block>(
            r##"{    if profile == "rdfs-property-chain-v1" {
        rules.extend(property_chain_rules(&input.terms, &input.quads)?);
    }
    rules.extend(user_rules.iter().cloned());
    let rules = normalize_rules(&rules)?;
}"##,
        )
        .unwrap(),
    );
    s.sequence(
        syn::parse_str::<Block>(
            r##"{    let program = compile_rules(&rules, &SortedVocabulary(&vocabulary))?;
    if CHECKED { check()?; }
    let seed = rule_seed(&program, kind.len(), &quads);
    let recipe = serde_json::to_vec(&(profile, &rules))?;
    if CHECKED { check()?; }
    let resumed = match base {
        Some(previous) => {
            let dictionary: HashMap<_, _> = vocabulary
                .iter()
                .enumerate()
                .map(|(id, term)| (term.as_str(), id as u32))
                .collect();
            incremental::attempt(
                previous,
                &recipe,
                &dictionary,
                &quads,
                &seed,
                &program,
                &kind,
            )?
        }
        None => None,
    };
    let result = if let Some(result) = resumed {
        result
    } else if CHECKED {
        saturation_control::run::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(
            &program, &kind, &seed, check,
        )?
    } else {
        let (result, _) = saturation::checked::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(
            &program, &kind, &seed,
        )
        .context("RULE_INVALID: inconsistent encoded rule program")?;
        result
    };
    rule_status(result.status)?;
    let inferred = result.inferred;
    let inferred_facts = inferred.len();
    drop((seed, program, kind));
    start(BuildPhase::Pack);
    if CHECKED { check()?; }
    let mut metadata = input.metadata;
    metadata.profile_id = profile.into();
    metadata.fixpoint_reached = true;
    metadata.semantic_fingerprint = format!(
        "{:x}",
        Sha256::digest([metadata.source_tree_digest.as_bytes(), &recipe].concat())
    );
    let pack = if CHECKED {
        let rows = source_statements_checked(
            quads,
            input.source_offsets,
            input.source_ids,
            inferred,
            check,
        )?;
        PackV4::from_sorted_statements_checked(vocabulary, rows, metadata, check)?
    } else {
        let mut rows = source_statements(
            quads,
            input.source_offsets,
            input.source_ids,
            inferred_facts,
        )?;
        rows.extend(inferred.into_iter().map(|quad| Statement {
            quad,
            asserted: false,
            sources: vec![],
        }));
        PackV4::from_sorted_statements(vocabulary, rows.sorted(), metadata)?
    };
    let explicit_facts = pack
        .quad_count()
        .checked_sub(inferred_facts)
        .context("inconsistent inferred fact count")?;
    let stats = Materialization {
        explicit_facts,
        inferred_facts,
        fixpoint_iterations: result.rounds,
        executed_rule_evaluations: result.evaluations,
    };
    Ok((pack, stats))
}"##,
        )
        .unwrap(),
    );
    println!(
        "def emitBuild {{α : Type}} (status : Nat) (explicit derived : List α) :=
  if status = 0 then some (explicit ++ derived) else none"
    );
    println!("def ruleTermId (located : Option Nat) : Option Nat :=");
    println!("  located.bind fun index => if index < 4294967296 then some index else none");
    println!("def translationRows (previous : Bool) (terms : Nat) : Nat := if previous then terms else 0");
}
