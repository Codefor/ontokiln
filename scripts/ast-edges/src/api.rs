//! Verify the public Engine routes and selected call sites below them.
//! A pattern is anchored at both ends. Only an explicit `..;` can skip
//! adapter statements. No nested AST search, test modules or textual matches.
use std::{collections::BTreeMap, fs};
use syn::{Block, Expr, ImplItem, Item, Stmt, Type, parse_quote};

pub(super) type Bodies = BTreeMap<String, Vec<(syn::Signature, Block)>>;

pub(super) fn read(path: &str) -> Bodies {
    let mut bodies = Bodies::new();
    for item in syn::parse_file(&fs::read_to_string(path).unwrap())
        .unwrap()
        .items
    {
        match item {
            Item::Fn(f) => bodies
                .entry(f.sig.ident.to_string())
                .or_default()
                .push((f.sig, *f.block)),
            Item::Impl(i) => {
                let Type::Path(ty) = *i.self_ty else { continue };
                let owner = &ty.path.segments.last().unwrap().ident;
                for m in i.items {
                    if let ImplItem::Fn(f) = m {
                        bodies
                            .entry(format!("{owner}::{}", f.sig.ident))
                            .or_default()
                            .push((f.sig, f.block));
                    }
                }
            }
            _ => {}
        }
    }
    bodies
}

fn matches(body: &[Stmt], pattern: &[Stmt]) -> bool {
    let Some((first, rest)) = pattern.split_first() else {
        return body.is_empty();
    };
    if matches!(first, Stmt::Expr(Expr::Range(r), Some(_)) if r.start.is_none() && r.end.is_none())
    {
        return (0..=body.len()).any(|i| matches(&body[i..], rest));
    }
    body.first() == Some(first) && matches(&body[1..], rest)
}

fn check(src: &Bodies, name: &str, pattern: Block) -> bool {
    let ok = matches!(src.get(name).map(Vec::as_slice), Some([(_, b)]) if matches(&b.stmts, &pattern.stmts));
    if !ok {
        eprintln!("Review API route at {name}");
    }
    ok
}

// The Dataset stream methods destructure several same-typed arguments.
// Changing [s, p, o] to [o, p, s] leaves the entire body unchanged.
pub(super) fn method(src: &Bodies, owner: &str, expected: syn::ImplItemFn) -> bool {
    let name = format!("{owner}::{}", expected.sig.ident);
    signature_and_body(src, &name, expected)
}

fn signature_and_body(src: &Bodies, name: &str, expected: syn::ImplItemFn) -> bool {
    let ok = matches!(src.get(name).map(Vec::as_slice), Some([(sig, body)])
        if sig == &expected.sig && body == &expected.block);
    if !ok {
        eprintln!("Review method signature and body at {name}");
    }
    ok
}

// These checks constrain the input and order of top-level matches. Their
// arms are separate adapter obligations, not implied by this comparison.
fn inputs(src: &Bodies, name: &str, expected: &[Expr]) -> bool {
    let Some([(_, body)]) = src.get(name).map(Vec::as_slice) else {
        return false;
    };
    let mut observed = body.stmts.iter().filter_map(|stmt| match stmt {
        Stmt::Expr(Expr::Match(m), _) => Some(&*m.expr),
        _ => None,
    });
    let ok = observed.by_ref().eq(expected);
    if !ok {
        eprintln!("Review match inputs at {name}");
    }
    ok
}

// The ordinary serializer is outside this route. The derived visitor below
// transforms the next request, so its entire body is checked separately.
fn query_dispatch(src: &Bodies) -> bool {
    let name = "EngineV4::execute_bound_overlay";
    let Some([(_, body)]) = src.get(name).map(Vec::as_slice) else {
        return false;
    };
    let [Stmt::Expr(Expr::MethodCall(call), None)] = body.stmts.as_slice() else {
        return false;
    };
    let mut call = call.clone();
    let Some(Expr::Closure(callback)) = call.args.last_mut() else {
        return false;
    };
    *callback.body = parse_quote!(());
    let expected: syn::ExprMethodCall =
        parse_quote!(self.with_bound_overlay(query, view, bindings, added, |results| ()));
    call == expected
}

macro_rules! route {
    ($src:ident, $name:literal, $body:block) => {
        check($src, $name, parse_quote!($body))
    };
}

fn prepare(e: &Bodies, c: &Bodies) -> bool {
    route!(c, "parse_source_with", {
        ..;
        let context = SourceContext {
            source,
            document,
            check,
        };
        let read_context = || format!("read RDF document {}", source.document_id);
        let answer = if CHECKED {
            let file = fs::File::open(&source.path).with_context(read_context)?;
            let (bytes, observed) = read_snapshot(file, check).with_context(read_context)?;
            frozen_input::verify_observed::<_, _, _, _, _, OxRdfInput<CHECKED>>(
                &context,
                &bytes,
                syntax,
                source.base_iri.clone(),
                &observed,
                &source.expected_sha256,
            )
        } else {
            let bytes = fs::read(&source.path).with_context(read_context)?;
            verify_plain_snapshot(source, &context, &bytes, syntax)
        };
        match answer {
            Answer::Accepted(parsed) => Ok(parsed),
            Answer::DigestMismatch => {
                anyhow::bail!("RDF source SHA-256 mismatch: {}", source.document_id)
            }
            Answer::Failed(error) => Err(error),
        }
    })
        && route!(c, "verify_plain_snapshot", {
            frozen_input::verify::<_, _, _, _, _, OxRdfInput<false>>(
                context, bytes, syntax, source.base_iri.clone(), &source.expected_sha256,
            )
        })
        && route!(e, "OntologyEngine::build", {
            publication::built(prepare_sources(sources).and_then(|p| p.build(&[], profile, rules)))
        })
        && route!(e, "OntologyEngine::build_prepared", {
            publication::built(prepared.build(additional_sources, profile, rules))
        })
        && route!(c, "prepare_sources", {
            prepare_sources_with::<false>(sources, &|| Ok(()))
        })
        && route!(c, "PreparedSources::build", {
            self.build_observed(additional_sources, profile, rules, |_| {})
        })
        && route!(c, "PreparedSources::build_observed", {
            start(BuildPhase::Normalize);
            let input = self.normalize(additional_sources)?;
            start(BuildPhase::Materialize);
            crate::v4_materialize::materialize_compiled(input, profile, rules, &mut start)
        })
        && route!(c, "PreparedSources::normalize", {
            self.append_sources::<false>(additional_sources, &|| Ok(()))?;
            compile_parsed(self.parsed_sources)
        })
        && route!(c, "PreparedSources::append_sources", {
            if additional_sources.is_empty() {
                return Ok(());
            }
            let seen = self
                .parsed_sources
                .iter()
                .map(|source| source.document.document_id.as_str())
                .collect();
            let additional = parse_sources::<CHECKED>(additional_sources, self.parsed_sources.len(), seen, check)?;
            self.parsed_sources.extend(additional);
            Ok(())
        })
        && route!(c, "Dictionary::last_is", {
            self.vocabulary.last() == Some(text)
        })
        && route!(c, "Dictionary::append", {
            self.vocabulary.push(text);
            self.kind.push(tag);
        })
        && route!(c, "Dictionary::write", {
            self.mappings[document][local as usize] = id;
        })
        && route!(c, "compile_parsed", {
            compile_parsed_with::<false>(parsed_sources, &|| Ok(()))
        })
        && route!(c, "compile_parsed_with", {
            let mut mappings = Vec::with_capacity(parsed_sources.len());
            let mut words = Vec::new();
            let document_count = parsed_sources.len();
            for (document, parsed) in parsed_sources.iter_mut().enumerate() {
                if CHECKED { check()?; }
                let terms = std::mem::take(&mut parsed.terms);
                reserve_source_words(&mut words, document_count, terms.len());
                mappings.push(vec![DEFAULT_GRAPH; terms.len()]);
                for (index, (term, local)) in terms.into_terms().enumerate() {
                    if CHECKED && index.is_multiple_of(NORMALIZE_CHECK_ROWS) { check()?; }
                    let (text, tag) = source_spelling(term);
                    words.push(source_ids::Word {
                        text,
                        document,
                        local,
                        tag,
                    });
                }
            }
            if CHECKED { check()?; }
            let table = Dictionary {
                vocabulary: Vec::new(),
                kind: Vec::new(),
                mappings,
            };
            let Dictionary {
                vocabulary,
                kind,
                mappings,
            } = if CHECKED {
                word_order::allocate(words, table, check)?
            } else {
                words.par_sort_unstable_by(|left, right| left.text.cmp(&right.text));
                source_ids::allocate(words.into_iter(), table)
            }
            .context("Pack v4 term ID space exhausted")?;
            if CHECKED { check()?; }
            ..;
            meta.documents = parsed_sources
                .iter()
                .map(|parsed| parsed.document.clone())
                .collect();
            let remap = |(document, mut parsed): (usize, ParsedSource)| -> Result<_> {
                let document_id = u32::try_from(document)?;
                let mapping = &mappings[document];
                for (index, quad) in parsed.quads.iter_mut().enumerate() {
                    if CHECKED && index.is_multiple_of(NORMALIZE_CHECK_ROWS) { check()?; }
                    *quad = term_remap::remap_quad(*quad, mapping, DEFAULT_GRAPH);
                }
                Ok((parsed.quads, document_id))
            };
            let remapped = if parsed_sources.len() == 1 {
                parsed_sources
                    .into_iter()
                    .enumerate()
                    .map(remap)
                    .collect::<Vec<Result<_>>>()
            } else {
                parsed_sources
                    .into_par_iter()
                    .enumerate()
                    .map(remap)
                    .collect::<Vec<Result<_>>>()
            };
            let remapped = remapped.into_iter().collect::<Result<Vec<_>>>()?;
            ..;
            let Facts { quads, source_ids } = source_ids::flatten(
                remapped.into_iter(),
                Facts {
                    quads: Vec::with_capacity(count),
                    source_ids: Vec::with_capacity(count),
                },
            );
            ..;
            Ok(CompiledSources {
                terms: vocabulary,
                quads,
                source_offsets: Vec::new(),
                source_ids,
                metadata: meta,
                kind,
            })
        })
        && route!(c, "Facts::repeat", {
            self.source_ids.extend(std::iter::repeat_n(document, count));
        })
        && route!(c, "Facts::extend", {
            self.quads.extend(rows);
        })
}

fn expansion_and_sources(m: &Bodies) -> bool {
    route!(m, "String::before", { self < other })
        && route!(m, "String::parse_kind", {
            Ok(term_kind(&self.parse::<Term>()?))
        })
        && route!(m, "I::pull", { self.next() })
        && route!(m, "expand_terms", {
            let Expanded {
                mut words,
                mut kinds,
                mut mapping,
            } = output;
            let mut old = 0;
            let mut current = original.pull();
            let mut extra = additions.pull();
            loop {
                let insert = match (&current, &extra) {
                    (Some(word), Some(next)) => next.before(word),
                    (None, Some(_)) => true,
                    (_, None) => false,
                };
                if insert {
                    let next = extra.expect("pending rule constant");
                    kinds.push(next.parse_kind()?);
                    words.push(next);
                    extra = additions.pull();
                } else if let Some(word) = current {
                    mapping[old] = words.len() as u32;
                    words.push(word);
                    kinds.push(old_kinds[old]);
                    old += 1;
                    current = original.pull();
                } else {
                    return Ok(Expanded {
                        words,
                        kinds,
                        mapping,
                    });
                }
            }
        })
        && route!(m, "materialize", {
            ..;
            ensure!(
                (0..pack.quad_count()).all(|row| pack.is_asserted(row)),
                "Pack v4 materialization requires asserted-only input"
            );
            if profile == "no-rules-v1"
                && pack.metadata().profile_id == "no-rules-v1"
                && pack.metadata().fixpoint_reached
            {
                let stats = Materialization {
                    explicit_facts: pack.quad_count(),
                    ..Materialization::default()
                };
                return Ok((pack, stats));
            }
            let kind = pack
                .terms()
                .iter()
                .map(|text| text.parse::<Term>().map(|term| term_kind(&term)))
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let mut quads = Vec::with_capacity(pack.quad_count());
            let mut source_offsets = Vec::with_capacity(pack.quad_count() + 1);
            let mut source_ids = Vec::new();
            source_offsets.push(0);
            for row in 0..pack.quad_count() {
                quads.push(pack.quad(row).expect("validated Pack row"));
                source_ids.extend_from_slice(pack.sources(row).expect("validated Pack provenance"));
                source_offsets.push(source_ids.len() as u64);
            }
            let input = CompiledSources {
                terms: pack.terms().to_vec(),
                quads,
                source_offsets,
                source_ids,
                metadata: pack.metadata().clone(),
                kind,
            };
            drop(pack);
            materialize_compiled(input, profile, user_rules, &mut |_| {})
        })
}

fn materialize(m: &Bodies, p: &Bodies, c: &Bodies) -> bool {
    route!(m, "Missing::known", {
        self.old
            .binary_search_by(|word| word.as_str().cmp(key))
            .is_ok()
    }) && route!(m, "SortedVocabulary::id", {
        let index = self
            .0
            .binary_search_by(|word| word.as_str().cmp(key))
            .ok()?;
        u32::try_from(index).ok()
    }) && route!(m, "Missing::insert", {
        self.extra.insert(key.to_owned());
    }) && route!(m, "tokens", {
        row.each_ref().map(|value| {
            rule_text::token::<_, _, _, _, slot_plan::Text, RdfCodec>(value.as_str(), "DEFAULT")
        })
    }) && route!(m, "rule_seed", {
        use std::borrow::Cow;
        let mut used = Vec::new();
        for rule in program {
            for atom in std::iter::once(&rule.head).chain(&rule.body) {
                let Cell::Fixed(id) = atom[2] else {
                    return Cow::Borrowed(quads);
                };
                used.push(id);
            }
        }
        if used.is_empty() {
            return Cow::Borrowed(&[]);
        }
        let mut active = vec![false; terms];
        for id in used {
            active[id as usize] = true;
        }
        let keep = |q: &&Quad| active[q[2] as usize];
        let count = quads.iter().filter(keep).count();
        if count > quads.len() / 2 {
            return Cow::Borrowed(quads);
        }
        let mut selected = Vec::with_capacity(count);
        selected.extend(quads.iter().filter(keep).copied());
        Cow::Owned(selected)
    }) && route!(m, "materialize_compiled", {
        materialize_with_base(input, profile, user_rules, start, None)
    }) && route!(m, "materialize_with_base", {
        materialize_inner::<false>(input, profile, user_rules, start, base, &|| Ok(()))
    }) && route!(m, "materialize_inner", {
        let mut rules = profile_rules(profile)?;
        ensure!(
            profile != "no-rules-v1" || user_rules.is_empty(),
            "UNSUPPORTED_RULE_PROFILE: no-rules does not accept rules"
        );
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
        if profile == "rdfs-property-chain-v1" {
            rules.extend(property_chain_rules(&input.terms, &input.quads)?);
        }
        rules.extend(user_rules.iter().cloned());
        let rules = normalize_rules(&rules)?;
        if CHECKED { check()?; }
        let atoms = rules
            .iter()
            .flat_map(|rule| std::iter::once(&rule.head).chain(&rule.body).map(tokens));
        let constants = constants::collect(
            atoms,
            Missing {
                old: &input.terms,
                extra: BTreeSet::new(),
            },
        )
        .extra;
        ensure!(
            input
                .terms
                .len()
                .checked_add(constants.len())
                .is_some_and(|len| len < u32::MAX as usize),
            "Pack v4 term ID space exhausted"
        );
        let mut quads = input.quads;
        let (vocabulary, kind) = if constants.is_empty() {
            (input.terms, input.kind)
        } else {
            let capacity = input.terms.len() + constants.len();
            let output = Expanded {
                mapping: vec![0; input.terms.len()],
                words: Vec::with_capacity(capacity),
                kinds: Vec::with_capacity(capacity),
            };
            let Expanded {
                words,
                kinds,
                mapping,
            } = expand_terms(
                input.terms.into_iter(),
                &input.kind,
                constants.into_iter(),
                output,
            )?;
            for quad in &mut quads {
                *quad = crate::v4::term_remap::remap_quad(*quad, &mapping, DEFAULT_GRAPH);
            }
            (words, kinds)
        };
        let program = compile_rules(&rules, &SortedVocabulary(&vocabulary))?;
        if CHECKED { check()?; }
        let seed = rule_seed(&program, kind.len(), &quads);
        let recipe = serde_json::to_vec(&(profile, &rules))?;
        if CHECKED { check()?; }
        let resumed = match base {
            Some(previous) => incremental::attempt(
                previous,
                &recipe,
                &vocabulary,
                &quads,
                &seed,
                &program,
                &kind,
            )?,
            None => None,
        };
        let result = if let Some(result) = resumed {
            result
        } else if CHECKED {
            saturation_control::run::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(
                &program, &kind, &seed, check,
            )?
        } else {
            let (result, _) =
                saturation::checked::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(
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
    }) && route!(m, "normalize_rules", {
        use rule_admission::Invalid;
        use rule_plan::InvalidFilter;
        rule_admission::validate(
            rules,
            HashSet::new(),
            "",
            slot_plan::Text,
            |rule: &Rule| -> Result<Normalized> {
                let body = rule_batch::traverse(&rule.body, |a: &Vec<String>| atom(a))?;
                let head = atom(&rule.head)?;
                let rows: Vec<_> = body.iter().map(tokens).collect();
                let names = rule_plan::slots::<_, slot_plan::Text>(rows.as_flattened());
                if let Some(h) = rule_plan::unbound::<_, slot_plan::Text>(&names, &tokens(&head)) {
                    bail!("UNSAFE_RULE: unbound head variable {h}");
                }
                let checks = rule_batch::traverse(&rule.filters, |f: &Filter| {
                    rule_plan::resolve::<_, slot_plan::Text>(
                        &names,
                        &f.var,
                        &f.op,
                        "isIRI",
                        "isResource",
                        "isLiteral",
                    )
                })
                .map_err(|e| {
                    anyhow::anyhow!(match e {
                        InvalidFilter::Unbound =>
                            "UNSUPPORTED_RULE_PROFILE: unbound filter variable",
                        InvalidFilter::Unsupported =>
                            "UNSUPPORTED_RULE_PROFILE: unsupported term-kind filter",
                    })
                })?;
                let slots = names.into_iter().map(str::to_owned).collect();
                Ok(Normalized {
                    rule_id: rule.rule_id.clone(),
                    head,
                    body,
                    filters: rule.filters.clone(),
                    slots,
                    checks,
                })
            },
        )
        .map_err(|error| match error {
            Invalid::Id => anyhow::anyhow!("RULE_INVALID: duplicate or empty rule id"),
            Invalid::Arity => anyhow::anyhow!("RULE_INVALID: rule requires 1..16 atoms"),
            Invalid::Rule(source) => source,
        })
    }) && route!(m, "compile_rules", {
        rule_batch::traverse(rules, |rule: &Normalized| {
            let slots: Vec<_> = rule.slots.iter().map(String::as_str).collect();
            let body: Vec<_> = rule.body.iter().map(tokens).collect();
            rule_plan::lower::<_, slot_plan::Text, _>(
                terms,
                &slots,
                &tokens(&rule.head),
                &body,
                rule.checks.clone(),
                DEFAULT_GRAPH,
            )
            .context("missing normalized rule term or variable")
        })
    }) && route!(c, "CompiledSources::into_pack", {
        let rows = source_statements(self.quads, self.source_offsets, self.source_ids, 0)?;
        PackV4::from_sorted_statements(self.terms, rows.sorted(), self.metadata)
    }) && order_and_index(c, p)
}

// Shared by the Engine route and K5. In particular, reject new copies of
// the order, extra row arrays and reordering of the shrink points.
#[rustfmt::skip]
pub(super) fn order_and_index(c: &Bodies, p: &Bodies) -> bool {
    route!(c, "source_statements", {
        let count = source_row_count(quads.len(), additional)?;
        let mut order = Vec::with_capacity(count);
        order.extend(
            quads
                .into_iter()
                .enumerate()
                .map(|(row, quad)| (quad, row as u32)),
        );
        Ok(SourceRows {
            order,
            offsets,
            ids,
        })
    }) && route!(c, "source_row_count", {
        let count = asserted
            .checked_add(additional)
            .context("Pack v4 row count overflow")?;
        ensure!(count < u32::MAX as usize, "Pack v4 row ID space exhausted");
        Ok(count)
    }) && route!(c, "source_statement", {
        if row == u32::MAX {
            return Statement {
                quad,
                asserted: false,
                sources: vec![],
            };
        }
        let (start, end) = source_ids::interval(offsets, row as usize);
        Statement {
            quad,
            asserted: true,
            sources: ids[start..end].to_vec(),
        }
    }) && route!(c, "SourceRows::extend", {
        self.order.extend(inferred.map(|row| {
            assert!(!row.asserted && row.sources.is_empty());
            (row.quad, u32::MAX)
        }));
    }) && route!(c, "SourceRows::sorted", {
        let Self {
            mut order,
            offsets,
            ids,
        } = self;
        order.par_sort_unstable_by_key(|&(quad, _)| quad);
        // Pop in the original sorted order, including ties. Keep the exact
        // remaining length visible to the Pack column builder.
        order.reverse();
        let count = order.len();
        (0..count).map(move |_| {
            let (quad, row) = order.pop().expect("one occurrence per sorted position");
            if trim_order(count, order.len()) {
                order.shrink_to_fit();
            }
            source_statement(quad, row, &offsets, &ids)
        })
    }) && route!(p, "PackV4::from_statements", {
        statements.par_sort_unstable_by_key(compile_rows::statement_key);
        Self::from_sorted_statements(terms, statements.into_iter(), metadata)
    }) && route!(p, "PackV4::from_sorted_statements", {
        Self::from_sorted_statements_with::<false>(terms, statements, metadata, &|| Ok(()))
    }) && route!(p, "PackV4::from_sorted_statements_with", {
        if CHECKED { check()?; }
        ensure!(
            terms.len() < u32::MAX as usize && statements.len() < u32::MAX as usize,
            "Pack v4 term/row ID space exhausted"
        );
        ensure!(!metadata.profile_id.is_empty(), "empty rule profile");
        ensure!(
            metadata.semantics == "rdf-dataset-union/v1",
            "unsupported Pack v4 dataset semantics"
        );
        for pair in terms.windows(2) {
            ensure!(pair[0] < pair[1], "Pack v4 terms must be sorted and unique");
        }
        let parsed = parse_dictionary(&terms)?;
        let mut documents = HashSet::new();
        for document in &metadata.documents {
            ensure!(
                !document.document_id.is_empty() && documents.insert(document.document_id.as_str()),
                "missing or duplicate source document ID"
            );
        }
        let capacity = statements.len();
        let validate = |statement: &Statement| -> Result<()> {
            let [g, s, p, o] = statement.quad;
            for id in [s, p, o]
                .into_iter()
                .chain((g != DEFAULT_GRAPH).then_some(g))
            {
                ensure!(
                    (id as usize) < parsed.len(),
                    "Pack v4 term ID out of bounds"
                );
            }
            ensure!(
                parsed[s as usize].is_resource(),
                "RDF subject must be an IRI or blank node"
            );
            ensure!(
                parsed[p as usize] == TermKind::Iri,
                "RDF predicate must be an IRI"
            );
            if g != DEFAULT_GRAPH {
                ensure!(
                    parsed[g as usize].is_resource(),
                    "RDF graph must be an IRI or blank node"
                );
            }
            ensure!(
                statement.asserted || statement.sources.is_empty(),
                "inferred facts cannot invent asserting documents"
            );
            for source in &statement.sources {
                ensure!(
                    (*source as usize) < metadata.documents.len(),
                    "Pack v4 source document ID out of bounds"
                );
            }
            Ok(())
        };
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
        let compile_rows::Columns {
            mut quads,
            flags,
            offsets: mut source_offsets,
            ids: source_ids,
        } = compile_rows::compact(
            checked,
            compile_rows::Columns {
                quads: Vec::with_capacity(capacity),
                flags: Vec::with_capacity(capacity),
                offsets: Vec::with_capacity(capacity + 1),
                ids: Vec::new(),
            },
        );
        status?;
        ensure!(
            metadata.fixpoint_reached || !flags.contains(&false),
            "Pack v4 inferred facts require a completed rule fixpoint"
        );
        let count = quads.len();
        if count < capacity / 2 {
            quads.shrink_to_fit();
            source_offsets.shrink_to_fit();
        }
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
        let pack = Self::assemble(
            terms,
            FactColumns {
                quads,
                asserted,
                source_offsets,
                source_ids,
            },
            spo,
            pos,
            osp,
            metadata,
        );
        pack.validate_with_terms::<CHECKED>(Some(&parsed), check)?;
        Ok(pack)
    }) && route!(p, "PackV4::is_asserted", {
        is_asserted(&self.asserted, row)
    }) && route!(p, "PackV4::sources", {
        let start = *self.source_offsets.get(row)? as usize;
        let end = *self.source_offsets.get(row + 1)? as usize;
        self.source_ids.get(start..end)
    })
}

fn save(e: &Bodies, r: &Bodies, p: &Bodies, controlled: &Bodies) -> bool {
    route!(e, "OntologyEngine::save_pack", {
        self.reasoner.save_pack(path)
    }) && route!(e, "OntologyEngine::pack", { self.reasoner.pack() })
        && route!(r, "EngineV4::save_pack", { self.pack.save(path) })
        && route!(p, "PackV4::save", {
            self.write_pack(path, None, &mut false)
        })
        && route!(p, "PackV4::save_checked", {
            let mut installed = false;
            let result = self.write_pack(path, Some(check), &mut installed);
            SaveOutcome { installed, result }
        })
        && route!(p, "PackV4::write_pack", {
            poll_save(check)?;
            let directory = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            fs::create_dir_all(directory)?;
            let metadata = if check.is_some() {
                let mut buffer = SaveBuffer::new(check);
                serde_json::to_writer(&mut buffer, &self.metadata)?;
                buffer.bytes
            } else {
                serde_json::to_vec(&self.metadata)?
            };
            poll_save(check)?;
            let mut dictionary_bytes = 0usize;
            let mut term_offsets = Vec::with_capacity(self.terms.len() + 1);
            term_offsets.push(0u64);
            for (index, term) in self.terms.iter().enumerate() {
                if index != 0 && index.is_multiple_of(4096) {
                    poll_save(check)?;
                }
                dictionary_bytes = dictionary_bytes.checked_add(term.len()).context("Pack v4 dictionary size overflow")?;
                term_offsets.push(dictionary_bytes as u64);
            }
            let facts = self.fact_columns();
            // Compute the length from validated resident columns, never from wire counts.
            let lengths = [
                std::mem::size_of_val(term_offsets.as_slice()),
                dictionary_bytes,
                std::mem::size_of_val(facts.quads),
                facts.asserted.len(),
                std::mem::size_of_val(self.spo.as_slice()),
                std::mem::size_of_val(self.pos.as_slice()),
                std::mem::size_of_val(self.osp.as_slice()),
                std::mem::size_of_val(facts.source_offsets),
                std::mem::size_of_val(facts.source_ids),
                metadata.len(),
            ];
            let bytes = lengths
                .into_iter()
                .try_fold(5 * 8usize, usize::checked_add)
                .context("Pack v4 body size overflow")?;
            if let Some(check) = check {
                check(SaveCheckpoint::OutputBytes(
                    bytes
                        .checked_add(HEADER_BYTES)
                        .context("Pack v4 file size overflow")?,
                ))?;
            }
            let mut temp = PendingFile {
                file: Some(NamedTempFile::new_in(directory)?),
                directory,
                path,
                check,
                installed,
            };
            if bytes > stream::WINDOW - HEADER_BYTES {
                return stream::publish(&mut temp, bytes, self, &term_offsets, &metadata);
            }
            let mut strings = SaveBuffer::new(check);
            for term in &self.terms {
                strings.write_all(term.as_bytes())?;
            }
            temp.publish(
                bytes,
                &body::Fields {
                    offsets: &term_offsets,
                    strings: &strings.bytes,
                    quads: facts.quads,
                    bitmap: facts.asserted,
                    spo: &self.spo,
                    pos: &self.pos,
                    osp: &self.osp,
                    source_offsets: facts.source_offsets,
                    source_ids: facts.source_ids,
                    metadata: &metadata,
                },
            )
        })
        && route!(controlled, "save_pack", {
            let start = Instant::now();
            let stop = Cell::new(None);
            let outcome = engine.pack().save_checked(path, &|checkpoint| {
                let status = if options.cancellation.is_cancelled() {
                    Status::Cancelled
                } else if options
                    .timeout
                    .is_some_and(|limit| start.elapsed() >= limit)
                {
                    Status::TimedOut
                } else if let SaveCheckpoint::OutputBytes(bytes) = checkpoint
                    && options.max_output_bytes.is_some_and(|limit| bytes > limit)
                {
                    Status::OutputBudgetExceeded
                } else {
                    return Ok(());
                };
                stop.set(Some(status));
                anyhow::bail!("Pack save stopped")
            });
            let (status, error) = match (outcome.result, stop.get()) {
                (Ok(()), _) => (Status::Complete, None),
                (Err(_), Some(status)) => (status, None),
                (Err(error), None) => (Status::Failed, Some(format!("{error:#}"))),
            };
            SaveReport {
                status,
                installed: outcome.installed,
                elapsed_ms: start.elapsed().as_secs_f64() * 1000.,
                error,
            }
        })
        && route!(p, "PendingFile::publish", {
            let mut body = Vec::new();
            body.try_reserve_exact(bytes)?;
            body::encode(&mut body, fields);
            ensure!(body.len() == bytes, "inconsistent Pack v4 encoded length");
            frame::publish(self, &body)
        })
}

fn decode(p: &Bodies) -> bool {
    route!(p, "PackV4::decode", {
        let body = match frame::verify::<V4Codec>(bytes) {
            frame::Checked::Truncated => anyhow::bail!("truncated Pack v4 header"),
            frame::Checked::Magic => anyhow::bail!("invalid Pack v4 header"),
            frame::Checked::Version(version) => anyhow::bail!("unsupported Pack format v{version}"),
            frame::Checked::Length => anyhow::bail!("Pack v4 body size mismatch"),
            frame::Checked::Checksum => anyhow::bail!("Pack v4 checksum mismatch"),
            frame::Checked::Body(body) => body,
        };
        let mut input = Input { body, offset: 0 };
        let fields = body::decode(&mut input)?;
        ensure!(input.offset == body.len(), "Pack v4 trailing bytes");
        Self::finish(fields)
    }) && route!(p, "PackV4::finish", {
        let body::Decoded {
            offsets: term_offsets,
            strings,
            quads,
            bitmap,
            spo,
            pos,
            osp,
            source_offsets,
            source_ids,
            metadata: encoded_metadata,
        } = fields;
        let string_bytes = strings.len();
        ensure!(
            term_offsets.first() == Some(&0) && term_offsets.last() == Some(&(string_bytes as u64)),
            "invalid Pack v4 term offsets"
        );
        let mut terms = Vec::with_capacity(term_offsets.len() - 1);
        for offsets in term_offsets.windows(2) {
            let (a, b) = (usize::try_from(offsets[0])?, usize::try_from(offsets[1])?);
            ensure!(a < b && b <= strings.len(), "invalid Pack v4 term boundary");
            terms.push(std::str::from_utf8(&strings[a..b])?.to_owned());
        }
        let asserted = bitmap.to_vec();
        let metadata: Metadata = serde_json::from_slice(encoded_metadata)?;
        let pack = Self::assemble(
            terms,
            FactColumns {
                quads,
                asserted,
                source_offsets,
                source_ids,
            },
            spo,
            pos,
            osp,
            metadata,
        );
        pack.validate()?;
        Ok((pack, encoded_metadata))
    })
}

fn load(e: &Bodies, a: &Bodies, p: &Bodies) -> bool {
    inputs(
        a,
        "load_pack",
        &[parse_quote!(binding::bind::<_, _, _, _, PackFormat>(
            &bytes,
            expected,
            &manifest.pack.sha256,
            &manifest.metadata,
        ))],
    ) && inputs(
        p,
        "PackV4::validate_with_terms",
        &[
            parse_quote!(bitmap::check(&self.asserted, self.quads.len())),
            parse_quote!(if CHECKED {
                validation::sources(self, check)?
            } else {
                self.provenance_integrity()
            }),
            parse_quote!(if CHECKED {
                validation::indexes(self, check)?
            } else {
                self.index_integrity()
            }),
        ],
    ) && route!(p, "PackV4::provenance_integrity", {
        provenance::check(
            &self.source_offsets,
            &self.source_ids,
            self.quads.len(),
            self.metadata.documents.len(),
            &self.asserted,
        )
    }) && route!(e, "OntologyEngine::load_pack", {
        publication::publish(PackV4::load(path))
    }) && route!(e, "OntologyEngine::load_pack_with_manifest", {
        publication::publish(crate::artifact::load_pack(path, manifest))
    }) && route!(e, "OntologyEngine::from_pack", {
        publication::publish(Ok(pack))
    }) && route!(a, "PackFormat::decode", {
        PackV4::from_bytes_with_metadata(bytes)
    }) && route!(e, "OntologyEngine::marked", {
        pack.metadata().fixpoint_reached
    }) && route!(p, "PackV4::load", {
        match stream::open(path).with_context(|| format!("read {}", path.display()))? {
            stream::Source::Inline(bytes) => Self::from_bytes(&bytes),
            stream::Source::Large(file) => Ok(file.decode(None)?.pack),
        }
    }) && route!(p, "PackV4::from_bytes", { Ok(Self::decode(bytes)?.0) })
        && route!(p, "PackV4::from_bytes_with_metadata", {
            let (pack, metadata) = Self::decode(bytes)?;
            Ok((pack, serde_json::from_slice(metadata)?))
        })
        && decode(p)
        && route!(p, "PackV4::terms", { &self.terms })
        && route!(p, "PackV4::metadata", { &self.metadata })
        && route!(p, "PackV4::term", {
            self.terms.get(id as usize).map(String::as_str)
        })
        && route!(p, "PackV4::term_id", {
            self.terms
                .binary_search_by(|value| value.as_str().cmp(term))
                .ok()
                .map(|index| index as u32)
        })
        && route!(p, "PackV4::quad", { self.quads.get(row).copied() })
        && route!(p, "PackV4::validate", { self.validate_with_terms::<false>(None, &|| Ok(())) })
}

fn derived_visitor(r: &Bodies) -> bool {
    method(
        r,
        "EngineV4",
        parse_quote! {
            pub fn visit_bound_overlay(
                &self,
                query: &Query,
                view: View,
                bindings: &[(oxrdf::Variable, oxrdf::Term)],
                added: &[[Term; 3]],
                visit: impl FnMut([Term; 3]) -> Result<()>,
            ) -> Result<()> {
                self.with_bound_overlay(query, view, bindings, added, |results| {
                    Self::visit_results(results, visit)
                })
            }
        },
    ) && method(
        r,
        "EngineV4",
        parse_quote! {
            fn visit_results(
                results: QueryResults<'_>,
                mut visit: impl FnMut([Term; 3]) -> Result<()>,
            ) -> Result<()> {
                match results {
                    QueryResults::Solutions(rows) => {
                        let mut slots = [0; 3];
                        for (slot, name) in slots.iter_mut().zip(["s", "p", "o"]) {
                            *slot = rows
                                .variables()
                                .iter()
                                .position(|v| v.as_str() == name)
                                .ok_or_else(|| {
                                    anyhow::anyhow!(
                                        "INVALID_QUERY|derived SELECT requires s, p and o columns"
                                    )
                                })?;
                        }
                        for row in rows {
                            let row = row?;
                            let [s, p, o] = slots.map(|slot| {
                                row.get(slot).cloned().ok_or_else(|| {
                                    anyhow::anyhow!(
                                        "INVALID_QUERY|derived query returned an unbound RDF term"
                                    )
                                })
                            });
                            let (s, p, o) = (s?, p?, o?);
                            ensure!(
                                matches!(s, Term::NamedNode(_) | Term::BlankNode(_))
                                    && matches!(p, Term::NamedNode(_)),
                                "INVALID_QUERY|derived query returned an invalid RDF subject or predicate"
                            );
                            visit([s, p, o])?;
                        }
                    }
                    QueryResults::Graph(rows) => {
                        // The evaluator allocates fresh template blanks per solution.
                        // A blank from a variable must still join with its source.
                        for row in rows {
                            let row = row?;
                            visit([row.subject.into(), row.predicate.into(), row.object])?;
                        }
                    }
                    QueryResults::Boolean(_) => {
                        anyhow::bail!("INVALID_QUERY|derived query requires SELECT or CONSTRUCT")
                    }
                }
                Ok(())
            }
        },
    )
}

fn dataset(e: &Bodies, r: &Bodies) -> bool {
    query_dispatch(r)
        && derived_visitor(r)
        && route!(e, "OntologyEngine::initialize", {
            Self {
                reasoner: EngineV4::new(pack),
                validation_graph: crate::shacl::NativeCache::default(),
                native_graph: crate::shacl::NativeCache::default(),
                shacl_schemas: crate::shacl::SchemaCache::default(),
            }
        })
        && route!(r, "EngineV4::with_bound_overlay", {
            ensure!(
                self.pack.metadata().fixpoint_reached || view == View::Asserted,
                "inferred/closure view requires completed materialization"
            );
            let names = delivery::names_for(
                view,
                &self.named_asserted,
                &self.named_inferred,
                &self.named_closure,
            );
            let overlay = overlay::build(&self.pack, added);
            let graph = Dataset {
                pack: &self.pack,
                view,
                names,
                overlay: &overlay,
                scope: None,
            };
            let evaluator = QueryEvaluator::new();
            let mut prepared = evaluator.prepare(query);
            for (variable, term) in bindings {
                prepared = prepared.substitute_variable(variable.clone(), term.clone());
            }
            consume(prepared.explain(graph).0?)
        })
        && method(
            r,
            "EngineV4",
            parse_quote! {
                pub fn new(pack: PackV4) -> Self {
                    let mut asserted = Vec::new();
                    let mut inferred = Vec::new();
                    let mut named_closure = Vec::new();
                    for (graph, has_asserted, has_inferred) in pack.named_graphs() {
                        if has_asserted {
                            delivery::register(&mut asserted, &mut inferred, graph, true, DEFAULT_GRAPH);
                        }
                        if has_inferred {
                            delivery::register(&mut asserted, &mut inferred, graph, false, DEFAULT_GRAPH);
                        }
                        named_closure.push(graph);
                    }
                    Self {
                        pack,
                        named_asserted: asserted,
                        named_inferred: inferred,
                        named_closure,
                    }
                }
            },
        )
        && method(
            r,
            "Vec",
            parse_quote! {
                fn insert_graph(&mut self, graph: u32) {
                    self.push(graph);
                }
            },
        )
        && method(
            r,
            "PackV4",
            parse_quote! {
                fn lookup(&self, term: &Term) -> Option<u32> {
                    self.term_id(&term.to_string())
                }
            },
        )
        && method(
            r,
            "PackV4",
            parse_quote! {
                fn read(&self, id: u32) -> io::Result<Term> {
                    self.term(id)
                        .ok_or_else(|| io::Error::other("invalid Pack v4 term ID"))?
                        .parse::<Term>()
                        .map_err(io::Error::other)
                }
            },
        )
        && method(
            r,
            "PackV4",
            parse_quote! {
                fn copy(term: &Term) -> Term {
                    term.clone()
                }
            },
        )
        && method(
            r,
            "Dataset",
            parse_quote! {
                fn internalize_term(&self, term: Term) -> io::Result<Encoded> {
                    Ok(overlay::internalize(self.pack, &term))
                }
            },
        )
        && method(
            r,
            "Dataset",
            parse_quote! {
                fn externalize_term(&self, term: Encoded) -> io::Result<Term> {
                    overlay::externalize(self.pack, term)
                }
            },
        )
        && method(
            r,
            "Dataset",
            parse_quote! {
                fn internal_named_graphs(&self) -> impl Iterator<Item = io::Result<Encoded>> + use<'a> {
                    self.names.iter().copied().map(|id| Ok(Encoded::Stored(id)))
                }
            },
        )
        && method(
            r,
            "Dataset",
            parse_quote! {
                fn contains_internal_graph_name(&self, graph: &Encoded) -> io::Result<bool> {
                    Ok(!delivery::matching_graph(self.names, graph).is_empty())
                }
            },
        )
        && method(
            r,
            "Term",
            parse_quote! {
                fn same(left: &Term, right: &Term) -> bool {
                    left == right
                }
            },
        )
        && method(
            r,
            "HashSet",
            parse_quote! {
                fn empty() -> Self {
                    Self::new()
                }
            },
        )
        && method(
            r,
            "HashSet",
            parse_quote! {
                fn add(&mut self, row: [Encoded; 3]) {
                    self.insert(row);
                }
            },
        )
        && method(
            r,
            "HashSet",
            parse_quote! {
                fn contains_row(&self, row: &[Encoded; 3]) -> bool {
                    self.contains(row)
                }
            },
        )
        && method(
            r,
            "Dataset",
            parse_quote! {
                fn internal_quads_for_pattern(
                    &self,
                    subject: Option<&Encoded>,
                    predicate: Option<&Encoded>,
                    object: Option<&Encoded>,
                    graph: Option<Option<&Encoded>>,
                ) -> impl Iterator<Item = io::Result<InternalQuad<Encoded>>> + use<'a> {
                    let names = graph.flatten().map_or(self.names, |name| {
                        delivery::matching_graph(self.names, name)
                    });
                    let scan = delivery::plan(names, subject, predicate, object, graph);
                    let pattern = [subject.cloned(), predicate.cloned(), object.cloned()];
                    let mut rows = self.overlay.iter();
                    let overlay_rows =
                        std::iter::from_fn(move || delivery::next_added(&mut rows, &pattern)).cloned();
                    delivery::dispatch(self, scan, self.view, overlay_rows)
                }
            },
        )
        && signature_and_body(
            r,
            "default_quad",
            parse_quote! {
                fn default_quad([subject, predicate, object]: [Encoded; 3]) -> io::Result<InternalQuad<Encoded>> {
                    Ok(InternalQuad {
                        subject,
                        predicate,
                        object,
                        graph_name: None,
                    })
                }
            },
        )
        && method(
            r,
            "Dataset",
            parse_quote! {
                fn empty() -> Rows<'a> {
                    Box::new(std::iter::empty())
                }
            },
        )
        && method(
            r,
            "Dataset",
            parse_quote! {
                fn added(extra: A) -> Rows<'a> {
                    Box::new(extra.map(default_quad))
                }
            },
        )
        && method(
            r,
            "Dataset",
            parse_quote! {
                fn union(&self, [s, p, o]: [Option<u32>; 3], view: View, mut extra: A) -> Rows<'a> {
                    if let Some(scope) = self.scope {
                        let overlay = self.overlay;
                        let rows = self
                            .pack
                            .checked_union_triples(s, p, o, view, || scope.check());
                        let packed = rows.filter_map(move |row| match row {
                            Ok(row) => overlay::base(overlay, row).map(default_quad),
                            Err(error) => Some(Err(error)),
                        });
                        return Box::new(packed.chain(extra.map(default_quad)));
                    }
                    let overlay = self.overlay;
                    let mut packed = Some(self.pack.union_triples(s, p, o, view));
                    Box::new(
                        std::iter::from_fn(move || delivery::next_union(&mut packed, overlay, &mut extra))
                            .map(default_quad),
                    )
                }
            },
        )
        && method(
            r,
            "Dataset",
            parse_quote! {
                fn named(&self, [s, p, o]: [Option<u32>; 3], graph: Option<u32>, view: View) -> Rows<'a> {
                    let mut rows = self.pack.matching(s, p, o, graph, view);
                    if let Some(scope) = self.scope {
                        let checked = rows.checked(|| scope.check()).filter_map(|row| match row {
                            Ok((_, quad)) => delivery::project(&quad, DEFAULT_GRAPH).map(Ok),
                            Err(error) => Some(Err(error)),
                        });
                        return Box::new(checked.map(|row| {
                            let ([subject, predicate, object], graph) = row?;
                            Ok(InternalQuad {
                                subject,
                                predicate,
                                object,
                                graph_name: Some(graph),
                            })
                        }));
                    }
                    let named = std::iter::from_fn(move || delivery::next_named(&mut rows, DEFAULT_GRAPH));
                    Box::new(named.map(|([subject, predicate, object], graph)| {
                        Ok(InternalQuad {
                            subject,
                            predicate,
                            object,
                            graph_name: Some(graph),
                        })
                    }))
                }
            },
        )
}

fn query(e: &Bodies, q: &Bodies, r: &Bodies) -> bool {
    route!(e, "OntologyEngine::query", {
        let admitted = crate::query::parse_local_query(query)?;
        self.reasoner.execute(&admitted, view)
    }) && route!(e, "OntologyEngine::query_bound", {
        self.query_with_overlay(query, view, parameters, rdf_bindings, values, &[])
    }) && route!(q, "parse_local_query", {
        local(
            text,
            request::Mode::Public,
            "only local SELECT/ASK queries are supported",
        )
    }) && route!(q, "local", {
        ..;
        ensure!(
            request::accepted(mode, kind, parsed.dataset().is_some()),
            "{message}"
        );
        Ok(parsed)
    }) && route!(r, "EngineV4::select_or_ask", {
        let query = SparqlParser::new().parse_query(text)?;
        ensure!(
            matches!(query, Query::Select { .. } | Query::Ask { .. }),
            "Pack v4 query requires SELECT or ASK"
        );
        self.execute(&query, view)
    }) && route!(r, "EngineV4::execute", {
        self.execute_bound(query, view, &[])
    }) && route!(r, "EngineV4::execute_bound", {
        self.execute_bound_overlay(query, view, bindings, &[])
    })
}

// The extracted derive loop calls a trait. Its closure adapter must forward
// the actual accumulated slice, then append each successful batch in full.
fn derived_pass() -> bool {
    let pass = read("src/engine/isolation.rs");
    method(
        &pass,
        "F",
        parse_quote! {
            fn run(&mut self, query: &T, visible: &[R]) -> Result<Vec<R>, E> {
                self(query, visible)
            }
        },
    ) && method(
        &pass,
        "F",
        parse_quote! {
            fn extend(overlay: &mut Vec<R>, rows: Vec<R>) {
                overlay.extend(rows);
            }
        },
    )
}

fn derived(e: &Bodies, q: &Bodies, r: &Bodies) -> bool {
    // The source proof handles the decision branches. Keep the two bounds
    // and all concrete set operations tied to this request's actual fields.
    inputs(
        e,
        "charge_derived",
        &[parse_quote!((
            visited <= max_intermediate_rows,
            seen.size() < max_derived_facts,
        ))],
    ) && method(
        e,
        "HashSet",
        parse_quote! {
            fn size(&self) -> u64 { self.len() as u64 }
        },
    ) && method(
        e,
        "HashSet",
        parse_quote! {
            fn known(&self, fact: &[Term; 3]) -> bool { self.contains(fact) }
        },
    ) && method(
        e,
        "HashSet",
        parse_quote! {
            fn remember(&mut self, fact: &[Term; 3]) -> bool { self.insert(fact.clone()) }
        },
    ) && route!(e, "OntologyEngine::query_with_derived", {
        let overlay = self.derive_overlay(view, parameters, rdf_bindings, values, options, None)?;
        self.query_with_overlay(query, view, parameters, rdf_bindings, values, &overlay)
    }) && route!(e, "OntologyEngine::derive_overlay", {
        let derived_queries = options.queries;
        let max_derived_facts = options.max_derived_facts;
        let max_intermediate_rows = options.max_intermediate_rows;
        use std::collections::HashSet;
        ensure!(
            derived_queries.len() <= 32,
            "INVALID_REQUEST|at most 32 derived queries are allowed"
        );
        let mut unique = HashSet::<[Term; 3]>::new();
        let mut visited = 0_u64;
        let bindings = rdf_bindings
            .iter()
            .map(|(name, value)| Ok((Variable::new(name)?, value.parse::<Term>()?)))
            .collect::<Result<Vec<_>>>()?;
        let scope = trace.as_ref().map(|trace| trace.scope);
        let mut scenario = trace.as_mut().and_then(|t| t.scenario.take());
        isolation::derive(
            derived_queries,
            |text: &String, overlay: &[[Term; 3]]| -> Result<_> {
                let previous = visited;
                let known = unique.len();
                let mut pass = || -> Result<_> {
                    let mut prepared = parameters::bind_tables(
                        crate::query::parse_local_derived_query(text)?,
                        parameters,
                        values,
                    )?;
                    let reserved = match &mut scenario {
                        Some(inputs) => inputs.bind_stage(&mut prepared)?,
                        None => None,
                    };
                    let is_select = matches!(prepared, spargebra::Query::Select { .. });
                    if is_select && !rdf_bindings.is_empty() {
                        let columns = crate::query::expose_bindings(
                            &mut prepared,
                            rdf_bindings.keys().cloned(),
                        )?
                        .context("INVALID_QUERY|missing derived SELECT projection")?;
                        ensure!(
                            crate::query::request::derived_columns(&columns),
                            "INVALID_QUERY|derived SELECT requires s, p and o columns"
                        );
                    }
                    let mut next = Vec::new();
                    let accept = |fact: [Term; 3]| -> Result<()> {
                        ensure!(
                            reserved != Some(&fact[1]),
                            "derived facts may not write the reserved input predicate"
                        );
                        match charge_derived(
                            &mut unique,
                            &fact,
                            visited,
                            max_intermediate_rows,
                            max_derived_facts,
                        ) {
                            DerivedCharge::Overflow => anyhow::bail!(
                                "BUDGET_EXHAUSTED|derived intermediate counter overflow"
                            ),
                            DerivedCharge::Rows => anyhow::bail!(
                                "BUDGET_EXHAUSTED|derived query intermediate row limit"
                            ),
                            DerivedCharge::Facts => {
                                anyhow::bail!("BUDGET_EXHAUSTED|derived query fact limit")
                            }
                            DerivedCharge::Accept(count, emit) => {
                                visited = count;
                                if emit {
                                    next.push(fact);
                                }
                            }
                        }
                        Ok(())
                    };
                    match scope {
                        Some(scope) => scope.visit_overlay(
                            &self.reasoner,
                            &prepared,
                            view,
                            &bindings,
                            overlay,
                            accept,
                        )?,
                        None => self
                            .reasoner
                            .visit_bound_overlay(&prepared, view, &bindings, overlay, accept)?,
                    }
                    Ok(next)
                };
                if let Some(trace) = &mut trace {
                    let (result, metrics) = trace.scope.measure(pass);
                    trace.stages.push(controlled::DerivedStage {
                        index: trace.stages.len() + 1,
                        complete: result.is_ok(),
                        intermediate_rows: visited - previous,
                        distinct_facts: unique.len() - known,
                        metrics,
                    });
                    result
                } else {
                    pass()
                }
            },
        )
    }) && route!(e, "OntologyEngine::query_with_overlay", {
        let request = BoundRequest {
            engine: &self.reasoner,
            query,
            view,
            parameters,
            rdf_bindings,
            values,
            overlay,
        };
        let plan = crate::query::request::run(&request)?;
        request.deliver(plan)
    }) && route!(e, "BoundRequest::prepare", {
        parameters::bind_tables(
            crate::query::parse_local_query(self.query)?,
            self.parameters,
            self.values,
        )
    }) && route!(e, "BoundRequest::execute", {
        Ok(BoundPlan {
            query,
            bindings,
            columns: None,
        })
    }) && route!(e, "BoundRequest::restrict", {
        plan.columns = Some(
            columns
                .into_iter()
                .map(Variable::new)
                .collect::<Result<Vec<_>, _>>()?,
        );
        Ok(plan)
    }) && route!(e, "BoundRequest::deliver", {
        let BoundPlan {
            query,
            bindings,
            columns,
        } = plan;
        let Some(columns) = columns else {
            return self
                .engine
                .execute_bound_overlay(&query, self.view, &bindings, self.overlay);
        };
        self.engine.execute_projected_bound_overlay(
            &query,
            self.view,
            &bindings,
            self.overlay,
            columns,
            |variables, columns| {
                let keep: BTreeSet<_> = columns.iter().collect();
                let mut slots: Vec<_> = variables.iter().cloned().map(Some).collect();
                crate::query::request::project(&mut slots, &keep)?;
                Ok(slots)
            },
        )
    }) && route!(q, "Option::restrict", {
        if self.as_ref().is_some_and(|variable| !keep.contains(variable)) {
            *self = None;
        }
        Ok(())
    }) && route!(r, "EngineV4::execute_projected_bound_overlay", {
        self.with_bound_overlay(query, view, bindings, added, |results| {
            let QueryResults::Solutions(rows) = results else {
                anyhow::bail!("expected SELECT result");
            };
            let slots = project(rows.variables(), &columns)?;
            let mut answer = Vec::new();
            let mut writer = QueryResultsSerializer::from_format(QueryResultsFormat::Json)
                .serialize_solutions_to_writer(&mut answer, columns)?;
            for row in rows {
                let row = row?;
                writer.serialize(
                    slots
                        .iter()
                        .enumerate()
                        .filter_map(|(index, var)| var.as_ref().zip(row.get(index))),
                )?;
            }
            writer.finish()?;
            Ok(answer)
        })
    }) && route!(e, "OntologyEngine::derived_query", {
        let parsed = crate::query::parse_local_derived_query(query)?;
        self.reasoner.execute(&parsed, view)
    }) && route!(q, "parse_local_derived_query", {
        local(
            text,
            request::Mode::Derived,
            "derived data requires a local SELECT s p o or CONSTRUCT query",
        )
    })
}

// The extracted budget loop takes an abstract session. Check that the
// concrete request uses the same key and counters for every callback.
fn request_visits(s: &Bodies) -> bool {
    method(
        s,
        "Composed",
        parse_quote! {
            fn cached(&self, key: &VisitKey) -> Option<Vec<Value>> {
                self.cached_rows(&key.0, &key.1).cloned()
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn cached_rows(&self, shape: &str, focus: &str) -> Option<&Vec<Value>> {
                self.cache.get(shape)?.cache.get(focus)
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn enter(&mut self, key: &VisitKey) -> Option<usize> {
                self.active.insert(key.clone()).then_some(self.active.len())
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn charge(&mut self, next: usize) {
                self.visits = next;
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn inner(&mut self, key: &VisitKey) -> Result<Vec<Value>> {
                self.evaluate_inner(&key.0, &key.1)
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn leave(&mut self, key: &VisitKey) {
                self.active.remove(key);
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn save(&mut self, key: VisitKey, result: &Vec<Value>) {
                if !self.unique_visits {
                    let (shape, key) = key;
                    self.cache.entry(shape).or_default().save(key, result);
                }
            }
        },
    ) && method(
        s,
        "FocusCache",
        parse_quote! {
            fn save(&mut self, key: String, result: &Vec<Value>) {
                self.cache.insert(key, result.clone());
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn reject(reason: budget::Stop) -> anyhow::Error {
                match reason {
                    budget::Stop::Cycle => {
                        anyhow::anyhow!("recursive SHACL shape evaluation is unsupported")
                    }
                    budget::Stop::Depth => {
                        ShaclBudgetExceeded("SHACL validation depth budget exceeded").into()
                    }
                    budget::Stop::Work => ShaclBudgetExceeded("SHACL evaluation budget exceeded").into(),
                }
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn evaluate(&mut self, shape: &str, focus: &str) -> Result<Vec<Value>> {
                self.queries.check()?;
                if let Some(rows) = self.cached_rows(shape, focus) {
                    return Ok(rows.clone());
                }
                self.evaluate_key(Self::visit_key(shape, focus))
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn conforms(&mut self, shape: &str, focus: &str) -> Result<bool> {
                self.queries.check()?;
                if let Some(rows) = self.cached_rows(shape, focus) {
                    return Ok(rows.is_empty());
                }
                self.evaluate_key(Self::visit_key(shape, focus))
                    .map(|rows| rows.is_empty())
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn visit_key(shape: &str, focus: &str) -> VisitKey {
                (shape.to_owned(), focus.to_owned())
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn evaluate_key(&mut self, key: VisitKey) -> Result<Vec<Value>> {
                budget::evaluate(self, key, self.max_depth, self.visits, self.work_budget)
            }
        },
    ) && method(
        s,
        "Composed",
        parse_quote! {
            fn visit(&mut self, shape: &String, node: &String) -> Result<Vec<R>> {
                let rows = self.evaluate(shape, node)?;
                let scope = self.queries.scope();
                charge_native(scope, NativeShaclStage::Report, rows.len())?;
                R::prepare(rows, scope)
            }
        },
    )
}

// Validate the native report loop's final emission and its shared display values.
fn native_report_rows(s: &Bodies) -> bool {
    let name = "native_rows";
    let Some([(_, body)]) = s.get(name).map(Vec::as_slice) else {
        return false;
    };
    let [.., Stmt::Expr(Expr::ForLoop(batch), None), _, _] = body.stmts.as_slice() else {
        return false;
    };
    let emit: Stmt = parse_quote! {
        if let Some(Object::Literal(lit)) = result.value() {
            let std::collections::hash_map::Entry::Vacant(entry) =
                recovered.entry((component, result.message(), lit.datatype(), lit))
            else {
                continue;
            };
            let spellings = originals
                .get(&(lit.datatype(), lit.clone()))
                .ok_or_else(|| anyhow::anyhow!("cannot recover original SHACL literal"))?;
            for spelling in spellings {
                emit(&entry.key().0, message, Some(spelling))?;
            }
            entry.insert(());
        } else if let Some(object) = result.value() {
            ensure!(
                !matches!(object, Object::Triple { .. }),
                "unsupported SHACL triple value"
            );
            let term = oxrdf::Term::from(object.clone());
            emit(&component, message, Some(&term.to_string()))?;
        } else {
            emit(&component, message, None)?;
        }
    };
    let wrapper = route!(s, "native_rows", {
        use rudof_rdf::rdf_core::term::Object;
        let window = 256;
        let short = values.len() <= 10 && report.len() <= 10;
        if short && !report.is_empty() {
            check()?;
        }
        let periodic = || if short { Ok(()) } else { check() };
        let charge = |amount| charge_native(scope, NativeShaclStage::Report, amount);
        let mut literal_results = false;
        let mut language_results = false;
        for candidates in report.chunks(window) {
            periodic()?;
            charge(candidates.len())?;
            literal_results = literal_results
                || candidates
                    .iter()
                    .any(|r| matches!(r.value(), Some(Object::Literal(_))));
            language_results = language_results
                || candidates.iter().any(|r| {
                    r.message()
                        .is_some_and(|m| m.starts_with("Unique lang failed for lang "))
                });
            if literal_results && language_results {
                break;
            }
        }
        let mut originals = HashMap::new();
        if literal_results {
            for (lexical_index, spelling) in values.iter().enumerate() {
                if lexical_index.is_multiple_of(window) {
                    periodic()?;
                    charge((values.len() - lexical_index).min(window))?;
                }
                if !spelling.starts_with('"') {
                    continue;
                }
                let Object::Literal(lit) = Object::try_from(native_term(spelling)?)? else {
                    anyhow::bail!("expected native literal")
                };
                originals
                    .entry((lit.datatype(), lit))
                    .or_insert_with(Vec::new)
                    .push(spelling);
            }
        }
        let mut rows = Vec::new();
        let mut recovered = HashMap::new();
        let mut labels = None;
        let mut row = |component: &str, message: &str| {
            let (focus, source) = labels.get_or_insert_with(|| (value(focus_term), value(shape)));
            json!({
                "focus_node": focus.as_str(), "focus_term": focus_term, "path": path,
                "message": message,
                "source_shape": source.as_str(), "shape_ref": source.as_str(),
                "source_constraint_component": component
            })
        };
        let mut emit = |component: &str, message: &str, spelling: Option<&str>| -> Result<()> {
            if rows.len().is_multiple_of(window) {
                periodic()?;
            }
            charge(1)?;
            let row = row(component, message);
            rows.push(match spelling {
                Some(spelling) => with_value(row, spelling),
                None => row,
            });
            Ok(())
        };
        let mut languages: BTreeMap<String, Vec<&str>> = BTreeMap::new();
        if language_results {
            for (language_index, text) in values.iter().enumerate() {
                if language_index.is_multiple_of(window) {
                    periodic()?;
                    charge((values.len() - language_index).min(window))?;
                }
                if text.starts_with('"')
                    && let oxrdf::Term::Literal(lit) = native_term(text)?
                    && let Some(lang) = lit.language()
                {
                    languages
                        .entry(lang.to_ascii_lowercase())
                        .or_default()
                        .push(text);
                }
            }
        }
        ..;
        check()?;
        Ok(rows)
    });
    wrapper
        && *batch.pat == parse_quote!((result_index, result))
        && *batch.expr == parse_quote!(report.iter().enumerate())
        && batch.body.stmts.first() == Some(&parse_quote! {
            if result_index.is_multiple_of(window) {
                periodic()?;
                charge((report.len() - result_index).min(window))?;
            }
        })
        && batch.body.stmts.last() == Some(&emit)
}

// Pack SHACL queries reuse the verified default-union adapter with named
// graphs disabled. Standalone Graphs retain their RDF dataset conversion.
fn validation_graph(g: &Bodies, r: &Bodies, q: &Bodies) -> bool {
    route!(g, "GraphSource::get", {
        self.in_scope(None).expect("validated Pack data graph")
    }) && route!(g, "GraphSource::in_scope", {
        match self {
            Self::Ready(g) => Ok(g),
            Self::Resident(engine) | Self::Embedded(engine) => {
                engine.validation_shape_graph(None, scope)
            }
        }
    }) && route!(g, "ValidationData::graph", {
        match self {
            Self::Memory(graph) => Ok(graph.graph),
            Self::Pack { graph, .. } => graph.in_scope(scope),
        }
    }) && route!(g, "ValidationData::prepare_queries", {
        match self {
            Self::Memory(g) => g.graph.prepare_queries(),
            Self::Pack { pack, graph } => Ok(PreparedQueries::new(*graph, Some(pack))),
        }
    }) && route!(g, "Graph::prepare_queries", {
        Ok(PreparedQueries::new(GraphSource::Ready(self), None))
    }) && route!(g, "Graph::outgoing", {
        self.triples
            .range([s.to_owned(), String::new(), String::new()]..)
            .take_while(move |t| t[0] == s)
    }) && route!(g, "PreparedQueries::new", {
        Self {
            source,
            pack,
            scope: None,
            dataset: RefCell::new(None),
            queries: RefCell::new(BTreeMap::new()),
        }
    }) && route!(g, "PreparedQueries::with_scope", {
        self.scope = scope;
        self
    }) && route!(g, "PreparedQueries::check", { check_scope(self.scope) })
        && route!(g, "PreparedQueries::scope", { self.scope })
        && route!(g, "ValidationData::visit_union", {
            let view = crate::shacl::targets::data_view();
            if let Some(scope) = scope {
                for triple in pack.checked_union_triples(Some(subject), predicate, None, view, || scope.check()) {
                    visit(triple?)?;
                }
            } else {
                for triple in pack.union_triples(Some(subject), predicate, None, view) {
                    visit(triple)?;
                }
            }
            Ok(())
        })
        && route!(g, "ValidationData::visit_objects", {
            match self {
                Self::Memory(graph) => {
                    for object in graph.object_terms(subject, predicate) {
                        visit(object)?;
                    }
                }
                Self::Pack { pack, .. } => {
                    if let (Some(s), Some(p)) = (pack.term_id(subject), pack.term_id(predicate)) {
                        Self::visit_union(pack, s, Some(p), scope, |[_, _, o]| {
                            visit(pack.term(o).expect("validated Pack term"))
                        })?;
                    }
                }
            }
            Ok(())
        })
        && route!(g, "ValidationData::visit_outgoing", {
            match self {
                Self::Memory(graph) => {
                    for [_, predicate, object] in graph.outgoing(subject) {
                        visit(predicate, object)?;
                    }
                }
                Self::Pack { pack, .. } => {
                    if let Some(s) = pack.term_id(subject) {
                        Self::visit_union(pack, s, None, scope, |[_, p, o]| {
                            visit(
                                pack.term(p).expect("validated Pack term"),
                                pack.term(o).expect("validated Pack term"),
                            )
                        })?;
                    }
                }
            }
            Ok(())
        })
        && route!(g, "check_scope", {
            if let Some(scope) = scope {
                scope.check()?;
            }
            Ok(())
        })
        && route!(r, "closure_dataset", { closure_source(pack, None) })
        && route!(r, "controlled_closure_dataset", {
            controlled::Metered {
                source: closure_source(pack, Some(scope)),
                scope,
            }
        })
        && route!(r, "closure_source", {
            static EMPTY: std::sync::LazyLock<HashSet<[Encoded; 3]>> =
                std::sync::LazyLock::new(HashSet::new);
            Dataset {
                pack,
                view: View::Closure,
                names: &[],
                overlay: &EMPTY,
                scope,
            }
        })
        && route!(q, "parse_local_select", {
            local(
                text,
                request::Mode::SelectOnly,
                "profile requires a local SELECT query",
            )
        })
        && route!(g, "PreparedQueries::plan", {
            let mut plans = self.queries.borrow_mut();
            if !plans.contains_key(text) {
                let query = if select_only {
                    crate::query::parse_local_select(text)?
                } else {
                    crate::query::parse_local_query(text)?
                };
                let variables = crate::query::query_variables(&query);
                plans.insert(text.to_owned(), QueryPlan { query, variables });
            }
            drop(plans);
            Ok(std::cell::Ref::map(self.queries.borrow(), |plans| {
                &plans[text]
            }))
        })
        && route!(g, "PreparedQueries::select_focus", {
            let plan = self.plan(text, true)?;
            ensure!(
                matches!(plan.query, spargebra::Query::Select { .. }),
                "profile requires a local SELECT query"
            );
            self.check()?;
            Ok(self
                .query_plan(plan, &BTreeMap::from([("this".into(), focus.into())]))?
                .1)
        })
        && route!(g, "PreparedQueries::query_bindings", {
            self.check()?;
            self.query_plan(self.plan(text, false)?, bindings)
        })
        && route!(g, "PreparedQueries::query_plan", {
            use oxigraph::{model::Variable, sparql::SparqlEvaluator};
            let bindings = bindings
                .iter()
                .filter(|(name, _)| plan.variables.contains(*name))
                .map(|(name, term)| (name.clone(), term.clone()))
                .collect::<BTreeMap<_, _>>();
            let mut parsed = plan.query.clone();
            drop(plan);
            ..;
            let mut evaluator = SparqlEvaluator::new().without_optimizations();
            if let Some(scope) = self.scope {
                evaluator = evaluator.with_cancellation_token(scope.cancellation());
            }
            let mut query = evaluator.for_query(parsed);
            for (name, term) in &bindings {
                query = query.substitute_variable(Variable::new(name)?, term.parse::<Term>()?);
            }
            if let Some(pack) = self.pack {
                query.dataset_mut().set_available_named_graphs(Vec::new());
                if let Some(scope) = self.scope {
                    let dataset = ontokiln_reasoner::v4::controlled_closure_dataset(pack, scope);
                    let result = Self::collect_query_results(
                        query.on_queryable_dataset(dataset).execute()?,
                        was_ask,
                    );
                    self.check()?;
                    return result;
                }
                return Self::collect_query_results(
                    query
                        .on_queryable_dataset(ontokiln_reasoner::v4::closure_dataset(pack))
                        .execute()?,
                    was_ask,
                );
            }
            let mut dataset = self.dataset.borrow_mut();
            if dataset.is_none() {
                *dataset = Some(self.source.get().query_dataset()?);
            }
            Self::collect_query_results(
                query
                    .on_queryable_dataset(dataset.as_ref().expect("SHACL dataset"))
                    .execute()?,
                was_ask,
            )
        })
}

fn shape_reads(g: &Bodies) -> bool {
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn pack<'a>(pack: &'a PackV4, scope: Option<&'a Execution<'a>>) -> ShapeGraph<'a> {
            ShapeGraph::Pack {
                pack,
                scope,
                objects: None,
            }
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn reuse_small_objects(&mut self) {
            if let Self::Pack { objects, .. } = self {
                *objects = Some(RefCell::new(ObjectCache::default()));
            }
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn external(&self) -> Option<&Graph> {
            match self {
                Self::Memory(graph) => Some(graph),
                Self::Pack { .. } => None,
            }
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        fn pack_rows<'a>(
            pack: &'a PackV4,
            scope: Option<&'a Execution<'a>>,
            [s, p, o]: [Option<u32>; 3],
        ) -> impl Iterator<Item = [u32; 3]> + 'a {
            let view = targets::data_view();
            let mut checked = scope.map(|scope| {
                pack.checked_union_triples(s, p, o, view, move || scope.check())
                    .map_while(std::result::Result::ok)
            });
            let mut ordinary = scope.is_none().then(|| pack.union_triples(s, p, o, view));
            std::iter::from_fn(move || match &mut checked {
                Some(rows) => rows.next(),
                None => ordinary.as_mut()?.next(),
            })
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        fn term(pack: &PackV4, id: u32) -> &str {
            pack.term(id).expect("validated Pack shape term")
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn outgoing<'a>(&'a self, s: &'a str) -> impl Iterator<Item = [&'a str; 3]> {
            let (mut memory, mut packed) = match self {
                Self::Memory(graph) => (Some(graph.outgoing(s)), None),
                Self::Pack { pack, scope, .. } => (
                    None,
                    pack.term_id(s).map(|s| {
                        Self::pack_rows(pack, *scope, [Some(s), None, None])
                            .map(|ids| ids.map(|id| Self::term(pack, id)))
                    }),
                ),
            };
            std::iter::from_fn(move || match memory.as_mut() {
                Some(rows) => rows
                    .next()
                    .map(|[s, p, o]| [s.as_str(), p.as_str(), o.as_str()]),
                None => packed.as_mut()?.next(),
            })
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn object_terms<'a>(
            &'a self,
            s: &'a str,
            p: &'a str,
        ) -> impl Iterator<Item = &'a str> {
            let (mut memory, mut packed, mut cached) = match self {
                Self::Memory(graph) => (Some(graph.object_terms(s, p)), None, None),
                Self::Pack {
                    pack,
                    scope,
                    objects,
                } => {
                    let (values, stream) = Self::pack_objects(pack, *scope, objects.as_ref(), s, p);
                    (None, stream, values.map(|rows| rows.into_iter().flatten()))
                }
            };
            std::iter::from_fn(move || match memory.as_mut() {
                Some(rows) => rows.next(),
                None => match cached.as_mut() {
                    Some(rows) => rows.next(),
                    None => packed.as_mut()?.next(),
                },
            })
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        fn pack_objects<'a>(
            pack: &'a PackV4,
            scope: Option<&'a Execution<'a>>,
            objects: Option<&RefCell<ObjectCache<'a>>>,
            subject: &str,
            predicate: &str,
        ) -> (
            Option<SmallObjects<'a>>,
            Option<impl Iterator<Item = &'a str>>,
        ) {
            let empty = [None; OBJECT_WINDOW];
            let mut may_cache = false;
            if let Some(objects) = objects {
                if scope.is_some_and(|scope| scope.check().is_err()) {
                    return (Some(empty), None);
                }
                let cache = objects.borrow();
                if let Some(values) = cache
                    .subjects
                    .get(subject)
                    .and_then(|predicates| predicates.get(predicate))
                {
                    return (Some(*values), None);
                }
                may_cache = cache.count < OBJECT_KEYS
                    && subject.len() <= OBJECT_KEY_BYTES
                    && predicate.len() <= OBJECT_KEY_BYTES;
            }
            let ids = pack
                .term_id(predicate)
                .and_then(|p| pack.term_id(subject).map(|s| [Some(s), Some(p), None]));
            let mut values = empty;
            if let Some([s, p, o]) = ids {
                let rows = Self::pack_rows(pack, scope, [s, p, o]).map(|[_, _, o]| Self::term(pack, o));
                if !may_cache
                    || pack
                        .matching(s, p, o, None, targets::data_view())
                        .size_hint()
                        .1
                        .is_none_or(|upper| upper > OBJECT_WINDOW)
                {
                    return (None, Some(rows));
                }
                for (slot, value) in values.iter_mut().zip(rows) {
                    *slot = Some(value);
                }
            }
            if let Some(objects) = objects.filter(|_| may_cache) {
                if scope.is_some_and(|scope| scope.check().is_err()) {
                    return (Some(empty), None);
                }
                let mut cache = objects.borrow_mut();
                cache
                    .subjects
                    .entry(subject.to_owned())
                    .or_default()
                    .insert(predicate.to_owned(), values);
                cache.count += 1;
            }
            (Some(values), None)
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn objects(&self, s: &str, p: &str) -> BTreeSet<String> {
            self.object_terms(s, p).map(str::to_owned).collect()
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn one(&self, s: &str, p: &str) -> Result<String> {
            Ok(self.one_term(s, p)?.to_owned())
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn one_term<'a>(&'a self, s: &'a str, p: &'a str) -> Result<&'a str> {
            let mut terms = self.object_terms(s, p);
            let first = terms.next();
            ensure!(
                first.is_some() && terms.next().is_none(),
                "Expected one value for {p}"
            );
            Ok(first.expect("one value"))
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn subjects(&self, p: &str, o: &str) -> BTreeSet<String> {
            self.subject_terms(p, Some(o))
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        fn subject_terms(&self, p: &str, o: Option<&str>) -> BTreeSet<String> {
            match self {
                Self::Memory(graph) => match o {
                    Some(o) => graph.subjects(p, o),
                    None => graph.with_predicate(p).map(|row| row[0].clone()).collect(),
                },
                Self::Pack { pack, scope, .. } => {
                    let Some(p) = pack.term_id(p) else {
                        return BTreeSet::new();
                    };
                    let o = match o {
                        Some(o) => {
                            let Some(id) = pack.term_id(o) else {
                                return BTreeSet::new();
                            };
                            Some(id)
                        }
                        None => None,
                    };
                    Self::pack_rows(pack, *scope, [None, Some(p), o])
                        .map(|[s, _, _]| Self::term(pack, s).to_owned())
                        .collect()
                }
            }
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        pub(super) fn has_type(&self, s: &str, class: &str) -> bool {
            let rdf_type = iri(&format!("{RDF}type"));
            let subclass = iri(&format!("{RDFS}subClassOf"));
            let mut pending: Vec<_> = self.object_terms(s, &rdf_type).collect();
            let mut seen = HashSet::new();
            while let Some(current) = pending.pop() {
                if current == class {
                    return true;
                }
                if seen.insert(current) {
                    pending.extend(self.object_terms(current, &subclass));
                }
            }
            false
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        fn typed(&self, class: &str) -> BTreeSet<String> {
            let rdf_type = iri(&format!("{RDF}type"));
            let subclass = iri(&format!("{RDFS}subClassOf"));
            let mut pending = vec![iri(&format!("{SH}{class}"))];
            let mut seen = HashSet::new();
            let mut instances = BTreeSet::new();
            while let Some(class) = pending.pop() {
                if seen.insert(class.clone()) {
                    instances.extend(self.subjects(&rdf_type, &class));
                    pending.extend(self.subjects(&subclass, &class));
                }
            }
            instances
        }
    }) &&
    method(g, "ShapeGraph", parse_quote! {
        fn subjects_of(&self, predicate: &str) -> BTreeSet<String> {
            self.subject_terms(&iri(&format!("{SH}{predicate}")), None)
        }
    })
}

pub(super) fn schema_cache(s: &Bodies) -> bool {
    route!(s, "SchemaCache::lock", {
        let locked = match scope {
            None => mutex.lock(),
            Some(scope) => loop {
                scope.check()?;
                match mutex.try_lock() {
                    Ok(guard) => break Ok(guard),
                    Err(TryLockError::Poisoned(error)) => break Err(error),
                    Err(TryLockError::WouldBlock) => {}
                }
                std::thread::sleep(Duration::from_millis(1));
            },
        };
        locked.map_err(|_| anyhow::anyhow!("SHACL schema cache poisoned"))
    }) && route!(s, "SchemaCache::get_or_compile", {
        let slot = {
            let mut directory = Self::lock(&self.configuration, scope)?;
            isolation::fetch(&mut *directory, key.to_owned(), shape.to_owned(), || {
                Ok::<_, anyhow::Error>(SchemaSlot::default())
            })?
        };
        // A configuration change can drop this slot from the directory.
        // The request still owns it and publishes only to this allocation.
        let mut cached = Self::lock(&slot, scope)?;
        if let Some(schema) = &*cached {
            return Ok(Arc::clone(schema));
        }
        let built = compile();
        crate::rdf_graph::check_scope(scope)?;
        let schema = Arc::new(built?);
        *cached = Some(Arc::clone(&schema));
        Ok(schema)
    })
}

fn validate(e: &Bodies, s: &Bodies) -> bool {
    route!(e, "OntologyEngine::validate", {
        let report =
            self.validate_in_scope::<Value>(shapes, selected_shapes, focus_node, max_depth, None)?;
        let mut output = json!({
            "conforms":report.conforms,
            "checked_shapes":report.checked,
            "violations":report.count,
        });
        output["report"] = crate::shacl::ValidationReport::into_value(report.report);
        Ok(output)
    }) && route!(e, "OntologyEngine::validate_in_scope", {
        crate::rdf_graph::check_scope(scope)?;
        let (shapes, data) = match shapes {
            Some(shapes) => (
                Some(self.validation_shape_graph(Some(shapes), scope)?),
                crate::rdf_graph::GraphSource::Resident(self),
            ),
            None => (None, crate::rdf_graph::GraphSource::Embedded(self)),
        };
        let report = crate::shacl::validate_with_native_cache(
            data,
            shapes,
            selected_shapes,
            focus_node,
            max_depth,
            crate::shacl::ValidationCaches {
                native: &self.native_graph,
                schemas: &self.shacl_schemas,
                pack: self.pack(),
            },
            scope,
        )?;
        crate::rdf_graph::check_scope(scope)?;
        Ok(report)
    }) && route!(e, "OntologyEngine::validation_shape_graph", {
        let shapes = match (shapes, scope) {
            (None, Some(scope)) => Some(self.data_graph_in_scope(Some(scope))?),
            (shapes, _) => shapes,
        };
        Ok(shapes.unwrap_or_else(|| self.data_graph()))
    }) && route!(e, "OntologyEngine::validate_shape_sources", {
        let shapes = read_shape_sources(sources, |_, _| {})?;
        self.validate(Some(&shapes), selected_shapes, focus_node, max_depth)
    }) && route!(e, "OntologyEngine::data_graph", {
        self.data_graph_in_scope(None)
            .expect("validated Pack data graph")
    }) && route!(e, "OntologyEngine::data_graph_in_scope", {
        self.validation_graph.get_or_build(scope, || {
            build_validation_graph(self.pack(), scope.map(|scope| move || scope.check()))
        })
    }) && route!(e, "build_validation_graph", {
        let view = crate::shacl::targets::data_view();
        let decode = |[s, p, o]: [u32; 3]| {
            [
                pack.term(s).expect("validated Pack subject ID").to_owned(),
                pack.term(p).expect("validated Pack predicate ID").to_owned(),
                pack.term(o).expect("validated Pack object ID").to_owned(),
            ]
        };
        let triples = if let Some(mut check) = check {
            let rows = pack
                .checked_union_triples(None, None, None, view, &mut check)
                .map(|row| row.map(decode))
                .collect::<std::io::Result<Vec<_>>>()?;
            check()?;
            rows.into_iter().collect()
        } else {
            pack.union_triples(None, None, None, view).map(decode).collect()
        };
        Ok(Graph { triples })
    }) && route!(s, "validate_with_native_cache", {
        validate_data(
            ValidationData::Pack {
                pack: caches.pack,
                graph: data,
            },
            shapes,
            selected,
            focus,
            max_depth,
            Some(caches),
            scope,
        )
    }) && method(
        s,
        "Composed",
        parse_quote! {
            fn check(&self) -> Result<()> {
                self.queries.check()?;
                self.data.check_error()
            }
        },
    ) && route!(s, "admit_embedded_shapes", {
        let has_predicate = |predicate| {
            pack.matching(None, Some(predicate), None, None, targets::data_view())
                .next()
                .is_some()
        };
        if pack.term_id(OWL_IMPORTS).is_some_and(has_predicate) {
            return admit_shapes(shapes.in_scope(scope)?, scope);
        }
        let terms = pack.terms();
        let first = terms.partition_point(|term| term.as_str() < SHAPES_IRI_PREFIX);
        for (offset, term) in terms[first..].iter().enumerate() {
            let Some(local) = term.strip_prefix(SHAPES_IRI_PREFIX) else {
                break;
            };
            crate::rdf_graph::check_scope(scope)?;
            let local = local.strip_suffix('>').expect("validated Pack IRI");
            if offset == MAX_ADMISSION_PROBES
                || (!supported_shapes_predicate(local) && has_predicate((first + offset) as u32))
            {
                return admit_shapes(shapes.in_scope(scope)?, scope);
            }
        }
        Ok(())
    }) && route!(s, "admit_shapes", {
        for t in &shapes.triples {
            crate::rdf_graph::check_scope(scope)?;
            if let Some(local) = value(&t[1]).strip_prefix(SH) {
                ensure!(
                    supported_shapes_predicate(local),
                    "unsupported Shapes predicate: {}",
                    t[1]
                );
            }
            ensure!(
                t[1] != OWL_IMPORTS,
                "remote Shapes imports are unsupported"
            );
        }
        Ok(())
    }) && route!(s, "visit_shape_rows", {
        check()?;
        if let Some(graph) = shapes.external()
            && reachable.len().saturating_mul(8) >= graph.triples.len()
        {
            for row in &graph.triples {
                check()?;
                if reachable.contains(&row[0]) {
                    visit([row[0].as_str(), row[1].as_str(), row[2].as_str()])?;
                }
            }
            return check();
        }
        for subject in reachable {
            check()?;
            for row in shapes.outgoing(subject) {
                check()?;
                visit(row)?;
            }
        }
        check()
    }) && route!(s, "validate_data", {
        let work_budget = usize::MAX;
        ensure!(max_depth > 0, "invalid SHACL validation depth");
        let mut shapes = match (shapes, &data, caches) {
            (Some(graph), _, _) => {
                admit_shapes(graph, scope)?;
                ShapeGraph::Memory(graph.indexed().with_spo())
            }
            (None, ValidationData::Pack { pack, graph }, Some(cache)) => {
                cache
                    .schemas
                    .embedded_admission
                    .get_or_build(scope, || {
                        Ok(admit_embedded_shapes(pack, *graph, scope).map_err(|e| e.to_string()))
                    })?
                    .as_ref()
                    .map_err(|error| anyhow::anyhow!("{error}"))?;
                ShapeGraph::pack(pack, scope)
            }
            _ => unreachable!("embedded shapes require a Pack"),
        };
        let queries = data.prepare_queries()?.with_scope(scope);
        let selected = selected
            .cloned()
            .unwrap_or_else(|| targets::discover(&shapes));
        queries.check()?;
        let graph = TargetGraph {
            shapes: &shapes,
            data: &data,
            queries: &queries,
        };
        let focus = focus.map(str::to_owned);
        let mut foci = Vec::with_capacity(selected.len());
        for shape in &selected {
            queries.check()?;
            let nodes = targets::choose(&graph, shape, focus.as_ref())?;
            queries.check()?;
            ensure!(
                nodes.len() <= work_budget,
                ShaclBudgetExceeded("SHACL focus budget exceeded")
            );
            foci.push(report::Group {
                shape: shape.clone(),
                nodes: nodes.into_iter().collect(),
            });
        }
        if foci.iter().flat_map(|group| &group.nodes).nth(1).is_some() {
            shapes.reuse_small_objects();
        }
        let mut reachable = selected.clone();
        let mut pending = selected.iter().cloned().collect::<Vec<_>>();
        let links = [
            "property",
            "target",
            "node",
            "not",
            "and",
            "or",
            "xone",
            "qualifiedValueShape",
            "path",
            "inversePath",
            "alternativePath",
            "zeroOrMorePath",
            "oneOrMorePath",
            "zeroOrOnePath",
            "in",
            "languageIn",
            "ignoredProperties",
            "sparql",
            "prefixes",
            "declare",
            "targetType",
            "parameter",
            "validator",
        ];
        let link_iris = links.map(|p| iri(&format!("{SH}{p}")));
        let logical_lists = ["and", "or", "xone"].map(|p| iri(&format!("{SH}{p}")));
        let disjoint = iri(&format!("{SH}qualifiedValueShapesDisjoint"));
        let property_link = iri(&format!("{SH}property"));
        let qualified = iri(&format!("{SH}qualifiedValueShape"));
        let mut scanned = BTreeSet::new();
        while let Some(node) = pending.pop() {
            queries.check()?;
            for t in shapes.outgoing(&node) {
                #[expect(clippy::needless_borrow, reason = "retain the approved disjoint sibling counterexample")]
                if t[1] == disjoint && value(&t[2]) == "true" {
                    for parent in shapes.subjects(&property_link, &node) {
                        for prop in shapes.object_terms(&parent, &property_link) {
                            for child in shapes.object_terms(prop, &qualified) {
                                if reachable.insert(child.to_owned()) {
                                    pending.push(child.to_owned());
                                }
                            }
                        }
                    }
                }
                if logical_lists.iter().any(|p| p == t[1])
                    && scanned.insert(t[2].to_owned())
                    && let Ok(members) = rdf_list(&shapes, t[2])
                {
                    for member in members {
                    if (member.starts_with('<') || member.starts_with("_:"))
                        && !reachable.contains(member)
                        {
                        reachable.insert(member.to_owned());
                        pending.push(member.to_owned());
                        }
                    }
                }
                if (t[2].starts_with("_:") || link_iris.iter().any(|p| t[1] == p.as_str()))
                    && (t[2].starts_with("_:") || t[2].starts_with('<'))
                    && reachable.insert(t[2].to_owned())
                {
                    pending.push(t[2].to_owned());
                }
            }
        }
        for component in shapes.subjects(
            &iri(&format!("{RDF}type")),
            &iri(&format!("{SH}ConstraintComponent")),
        ) {
            let mut pending = vec![component];
            while let Some(node) = pending.pop() {
                queries.check()?;
                if reachable.insert(node.clone()) {
                    pending.extend(
                        shapes
                            .outgoing(&node)
                            .filter(|t| {
                                t[2].starts_with("_:") || link_iris.iter().any(|p| t[1] == p.as_str())
                            })
                            .map(|t| t[2].to_owned()),
                    );
                }
            }
        }
        visit_shape_rows(
            &shapes,
            &reachable,
            || queries.check(),
            |t| {
                ensure!(
                    t[1] != sh_iri!("js") && t[1] != sh_iri!("rule"),
                    "SHACL JS/rules are outside inference=none, advanced=false validation"
                );
                Ok(())
            },
        )?;
        validate_composed(
            &data,
            &queries,
            &shapes,
            &reachable,
            &foci,
            ValidationLimits {
                max_depth,
                work_budget,
            },
            caches,
        )
    }) && route!(s, "value_graph", {
        use shacl_ir::compiled::component_ir::ComponentIR;
        let wrong_path = match (shape.path(), path) {
            (None, None) => false,
            (Some(SHACLPath::Predicate { pred }), Some(path)) => path != iri(pred.as_str()),
            _ => true,
        };
        let value_local = |component: &ComponentIR| {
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
        };
        if wrong_path
            || shape.closed()
            || shape.reifier_info().is_some()
            || !shape.property_shapes().is_empty()
            || shape.components().is_empty()
            || !shape.components().iter().all(|component| value_local(component) || matches!(component, ComponentIR::Class(_)))
        {
            return Ok(None);
        }
        let has_class = shape
            .components()
            .iter()
            .any(|component| !value_local(component));
        if has_class && embedded.is_none() {
            return Ok(None);
        }
        let mut graph = InMemoryGraph::new();
        let projected = if let Some(path) = path {
            let predicate = native_term(path)?;
            let overlap = has_class
                && matches!(
                    path,
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>"
                        | "<http://www.w3.org/2000/01/rdf-schema#subClassOf>"
                );
            let subject = matches!(focus, oxrdf::Term::NamedNode(_) | oxrdf::Term::BlankNode(_));
            let mut objects = HashSet::new();
            for (index, object) in values.iter().enumerate() {
                if index % 256 == 0 {
                    check()?;
                }
                if overlap {
                    add_native(&mut graph, focus, &predicate, &native_term(object)?)?;
                } else {
                    let object = native_term(object)?;
                    ensure!(
                        subject,
                        "SHACL input failed: subject must be an IRI or blank node"
                    );
                    ensure!(
                        matches!(predicate, oxrdf::Term::NamedNode(_)),
                        "SHACL input failed: predicate must be an IRI"
                    );
                    objects.insert(object);
                }
            }
            if overlap {
                None
            } else {
                let entry = subject.then(|| (focus.clone(), FocusNodes::new(objects)));
                Some(ValueNodes::new(entry.into_iter()))
            }
        } else {
            Some(ValueNodes::new(std::iter::once((
                focus.clone(),
                FocusNodes::single(focus.clone()),
            ))))
        };
        if has_class
            && let Some(pack) = embedded
            && !add_class_context(pack, &mut graph, values, scope, &mut check)?
        {
            return Ok(None);
        }
        let graph = ValueProjection {
            graph,
            values: projected,
        };
        check()?;
        Ok(Some(graph))
    }) && route!(s, "validate_projected", {
        if shape.deactivated() {
            return Ok(Vec::new());
        }
        let ValueProjection { graph, values } = projection;
        let mut native = NativeEngine::new();
        let mut metered;
        let runner: &mut dyn Engine<InMemoryGraph> = match scope {
            Some(scope) => {
                metered = NativeMeter {
                    runner: &mut native,
                    scope,
                };
                &mut metered
            }
            None => &mut native,
        };
        let values = match values {
            Some(values) => values,
            None => {
                check()?;
                shape
                    .value_nodes(&graph, &FocusNodes::single(focus), runner)
                    .map_err(|e| anyhow::anyhow!("SHACL execution failed: {e}"))?
            }
        };
        let mut rows = Vec::new();
        for component in shape.components() {
            check()?;
            rows.extend(
                runner
                    .evaluate(
                        &graph,
                        shape,
                        component,
                        &values,
                        Some(shape),
                        shape.path(),
                        schema,
                    )
                    .map_err(|e| anyhow::anyhow!("SHACL execution failed: {e}"))?,
            );
        }
        Ok(rows)
    }) && route!(s, "add_class_context", {
        let Some(rdf_type) = pack.term_id("<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>") else {
            return Ok(true);
        };
        // A wider visit can reuse the complete native graph across focus nodes.
        let mut remaining = 4096;
        let mut types = BTreeSet::new();
        let decode = |id| native_term(pack.term(id).expect("validated Pack term"));
        let mut insert = |[s, p, o]: [u32; 3]| add_native(graph, &decode(s)?, &decode(p)?, &decode(o)?);
        for value in values {
            check()?;
            let Some(subject) = pack.term_id(value) else {
                continue;
            };
            if !visit_class_rows(
                pack,
                subject,
                rdf_type,
                &mut remaining,
                scope,
                &mut check,
                |row| {
                    types.insert(row[2]);
                    insert(row)
                },
            )? {
                return Ok(false);
            }
        }
        // The pinned native Class validator reads one subclass step from each type.
        if let Some(subclass) = pack.term_id("<http://www.w3.org/2000/01/rdf-schema#subClassOf>") {
            for subject in types {
                if !visit_class_rows(
                    pack,
                    subject,
                    subclass,
                    &mut remaining,
                    scope,
                    &mut check,
                    &mut insert,
                )? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }) && route!(s, "visit_class_rows", {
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
        charge_native(scope, NativeShaclStage::Graph, width)?;
        *remaining = left;
        for row in pack.checked_union_triples(Some(subject), Some(predicate), None, view, check) {
            visit(row?)?;
        }
        Ok(true)
    }) && route!(s, "NativeCache::default", {
        Self {
            ready: OnceLock::new(),
            building: Mutex::new(()),
        }
    }) && route!(s, "NativeCache::get", {
        self.ready.get()
    }) && route!(s, "NativeCache::lock", {
        let Some(scope) = scope else {
            return Ok(self.building.lock().unwrap_or_else(PoisonError::into_inner));
        };
        loop {
            scope.check()?;
            match self.building.try_lock() {
                Ok(guard) => return Ok(guard),
                Err(TryLockError::Poisoned(error)) => return Ok(error.into_inner()),
                Err(TryLockError::WouldBlock) => std::thread::sleep(Duration::from_millis(1)),
            }
        }
    }) && schema_cache(s) && route!(s, "NativeCache::get_or_build", {
        crate::rdf_graph::check_scope(scope)?;
        if let Some(ready) = self.get() {
            return Self::graph(ready);
        }
        let _builder = self.lock(scope)?;
        crate::rdf_graph::check_scope(scope)?;
        if let Some(ready) = self.get() {
            return Self::graph(ready);
        }
        let built = build();
        // A request stop is local. The next reader can start a fresh build.
        crate::rdf_graph::check_scope(scope)?;
        Self::graph(self.ready.get_or_init(|| built.map_err(|e| e.to_string())))
    }) && route!(s, "NativeCache::graph", {
        ready
            .as_ref()
            .map_err(|message| anyhow::anyhow!("SHACL input failed: {message}"))
    }) && route!(s, "build_pack_native", {
        let mut graph = InMemoryGraph::new();
        let decode = |id| native_term(pack.term(id).expect("validated Pack term"));
        let mut add = |ids: [u32; 3]| -> Result<()> {
            let [s, p, o] = match &mut terms {
                PackNativeTerms::Dense(terms) => {
                    for id in ids {
                        let slot = &mut terms[id as usize];
                        if slot.is_none() {
                            *slot = Some(decode(id)?);
                        }
                    }
                    ids.map(|id| terms[id as usize].as_ref().expect("decoded Pack term"))
                }
                PackNativeTerms::Sparse(terms) => {
                    for id in ids {
                        if let std::collections::hash_map::Entry::Vacant(entry) = terms.entry(id) {
                            entry.insert(decode(id)?);
                        }
                    }
                    ids.map(|id| &terms[&id])
                }
            };
            add_native(&mut graph, s, p, o)?;
            Ok(())
        };
        if let Some(mut check) = check {
            for ids in pack.checked_union_triples(None, None, None, targets::data_view(), &mut check) {
                add(ids?)?;
            }
            check()?;
        } else {
            for ids in pack.union_triples(None, None, None, targets::data_view()) {
                add(ids)?;
            }
        }
        Ok(graph)
    }) && route!(s, "native_graph", {
        crate::rdf_graph::check_scope(scope)?;
        let _build = profile::native_build();
        let packed = match data {
            ValidationData::Pack {
                pack,
                graph: crate::rdf_graph::GraphSource::Resident(_),
            } => {
                charge_native(scope, NativeShaclStage::Graph, pack.quad_count())?;
                charge_native(scope, NativeShaclStage::Graph, pack.term_count())?;
                Some((*pack, PackNativeTerms::Dense(vec![None; pack.term_count()])))
            }
            ValidationData::Pack {
                pack,
                graph: crate::rdf_graph::GraphSource::Embedded(_),
            } => {
                charge_native(scope, NativeShaclStage::Graph, pack.quad_count())?;
                Some((*pack, PackNativeTerms::Sparse(HashMap::new())))
            }
            _ => None,
        };
        if let Some((pack, terms)) = packed {
            return build_pack_native(pack, terms, scope.map(|scope| move || scope.check()));
        }

        let mut graph = InMemoryGraph::new();
        let triples = &data.graph(scope)?.triples;
        charge_native(scope, NativeShaclStage::Graph, triples.len())?;
        let mut terms = HashMap::new();
        for (index, term) in triples.iter().flatten().enumerate() {
            if index % 256 == 0 {
                crate::rdf_graph::check_scope(scope)?;
            }
            if !terms.contains_key(term.as_str()) {
                terms.insert(term.as_str(), native_term(term)?);
            }
        }
        for (index, [s, p, o]) in triples.iter().enumerate() {
            if index % 256 == 0 {
                crate::rdf_graph::check_scope(scope)?;
            }
            add_native(
                &mut graph,
                &terms[s.as_str()],
                &terms[p.as_str()],
                &terms[o.as_str()],
            )?;
        }
        crate::rdf_graph::check_scope(scope)?;
        Ok(graph)
    }) && route!(s, "add_native", {
        let subject: oxrdf::NamedOrBlankNodeRef<'_> = match s {
            oxrdf::Term::NamedNode(node) => node.as_ref().into(),
            oxrdf::Term::BlankNode(node) => node.as_ref().into(),
            _ => anyhow::bail!("SHACL input failed: subject must be an IRI or blank node"),
        };
        let predicate = match p {
            oxrdf::Term::NamedNode(node) => node.as_ref(),
            _ => anyhow::bail!("SHACL input failed: predicate must be an IRI"),
        };
        graph.add_triple_ref(subject, predicate, o.as_ref())?;
        Ok(())
    }) && route!(s, "native_path", {
        use SHACLPath::*;
        match path {
            Predicate { .. } => {
                if reversed {
                    SHACLPath::inverse(path.clone())
                } else {
                    path.clone()
                }
            }
            Inverse { path } => native_path(path, !reversed),
            Sequence { paths } => {
                let mut steps: Vec<_> = paths.iter().map(|p| native_path(p, reversed)).collect();
                if reversed {
                    steps.reverse();
                }
                SHACLPath::sequence(steps)
            }
            Alternative { paths } => {
                SHACLPath::alternative(paths.iter().map(|p| native_path(p, reversed)).collect())
            }
            ZeroOrMore { path } => SHACLPath::zero_or_more(native_path(path, reversed)),
            OneOrMore { path } => SHACLPath::one_or_more(native_path(path, reversed)),
            ZeroOrOne { path } => SHACLPath::zero_or_one(native_path(path, reversed)),
        }
    }) && route!(s, "allows_empty_path", {
        use path::{Node, Op};
        ensure!(
            fuel > 0,
            ShaclBudgetExceeded("SHACL path depth budget exceeded")
        );
        let Node::Apply(op, children) = path::resolve(graph, key)? else {
            return Ok(false);
        };
        match op {
            Op::Star | Op::Optional => Ok(true),
            Op::Plus | Op::Inverse | Op::Sequence | Op::Alternative => {
                let any = matches!(op, Op::Alternative);
                for child in &children {
                    if allows_empty_path(graph, child, fuel - 1)? == any {
                        return Ok(any);
                    }
                }
                Ok(!any)
            }
        }
    }) && route!(s, "Validators::report", {
        let mut report = self.direct_report();
        report["source_constraint_component"] = json!(value(component));
        report["value"] = json!(value(node));
        report["value_term"] = json!(node);
        report
    }) && route!(s, "original_values", {
        ..;
        if compiled.closed() {
            let allowed: BTreeSet<_> = compiled
                .allowed_properties()
                .iter()
                .map(|p| iri(p.as_str()))
                .collect();
            for node in values {
                data.visit_outgoing(node, scope, |predicate, object| {
                    charge_native(scope, NativeShaclStage::Constraint, 1)?;
                    if !allowed.contains(predicate) {
                        ensure!(
                            rows.len() < 4096,
                            ShaclBudgetExceeded("SHACL closed report budget exceeded")
                        );
                        charge_native(scope, NativeShaclStage::Report, 1)?;
                        let mut row = with_value(violation("ClosedConstraintComponent"), object);
                        row["path"] = json!(predicate);
                        row["subject_term"] = json!(node);
                        rows.push(row);
                    }
                    Ok(())
                })?;
            }
        }
        let mut lexical_offset = 0usize;
        let mut checked_lexical = false;
        for check in compiled.components() {
            let component = match check {
                ComponentIR::Pattern(_) => "PatternConstraintComponent",
                ComponentIR::MinLength(_) => "MinLengthConstraintComponent",
                ComponentIR::MaxLength(_) => "MaxLengthConstraintComponent",
                _ => continue,
            };
            charge_native(scope, NativeShaclStage::Constraint, values.len())?;
            for node in values {
                if lexical_offset == 0 {
                    crate::rdf_graph::check_scope(scope)?;
                    checked_lexical = true;
                }
                lexical_offset = (lexical_offset + 1) % 256;
                let text = value(node);
                let pass = !node.starts_with("_:")
                    && match check {
                        ComponentIR::Pattern(pattern) => pattern.match_str(&text),
                        ComponentIR::MinLength(limit) => {
                            text.chars().count() as isize >= limit.min_length()
                        }
                        ComponentIR::MaxLength(limit) => {
                            text.chars().count() as isize <= limit.max_length()
                        }
                        _ => unreachable!(),
                    };
                if !pass {
                    charge_native(scope, NativeShaclStage::Report, 1)?;
                    let mut result = violation(component);
                    result["value"] = Value::String(text);
                    result["value_term"] = json!(node);
                    rows.push(result);
                }
            }
        }
        if checked_lexical {
            crate::rdf_graph::check_scope(scope)?;
        }
        Ok(rows)
    }) && route!(s, "rdf_list", {
        const NIL: &str = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#nil>";
        const FIRST: &str = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>";
        const REST: &str = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>";
        let mut node = head;
        let mut result = vec![];
        let mut seen = BTreeSet::new();
        while node != NIL {
            ensure!(
                seen.insert(node) && list_room(result.len()),
                "invalid or oversized SHACL list"
            );
            result.push(shapes.one_term(node, FIRST)?);
            node = shapes.one_term(node, REST)?;
        }
        Ok(result)
    }) && route!(s, "language_values", {
        let mut rows = Vec::new();
        for head in shapes.object_terms(shape, sh_iri!("languageIn")) {
            crate::rdf_graph::check_scope(scope)?;
            let ranges = rdf_list(shapes, head)?
                .into_iter()
                .map(|term| {
                    let oxrdf::Term::Literal(range) = native_term(term)? else {
                        anyhow::bail!("sh:languageIn requires string ranges")
                    };
                    ensure!(
                        range.datatype() == oxrdf::vocab::xsd::STRING,
                        "sh:languageIn requires string ranges"
                    );
                    Ok(range.value().to_ascii_lowercase())
                })
                .collect::<Result<Vec<_>>>()?;
            let values_per_window = 256 / ranges.len().max(1);
            for (index, node) in values.iter().enumerate() {
                if index.is_multiple_of(values_per_window) {
                    crate::rdf_graph::check_scope(scope)?;
                }
                let matches = match native_term(node)? {
                    oxrdf::Term::Literal(literal) => literal.language().is_some_and(|tag| {
                        ranges.iter().any(|r| {
                            r == "*"
                                || tag == r
                                || tag
                                    .strip_prefix(r)
                                    .is_some_and(|suffix| suffix.starts_with('-'))
                        })
                    }),
                    _ => false,
                };
                if !matches {
                    rows.push(with_value(violation("LanguageInConstraintComponent"), node));
                }
            }
            crate::rdf_graph::check_scope(scope)?;
        }
        Ok(rows)
    }) && route!(s, "PreparedPath::allows_empty", {
        if let Some(nullable) = self.nullable.get() {
            return Ok(nullable);
        }
        let nullable = allows_empty_path(shapes, &self.key, 32)?;
        queries.check()?;
        self.nullable.set(Some(nullable));
        Ok(nullable)
    }) && route!(s, "Composed::prepare_path", {
        if let Some(path) = self.paths.get(shape) {
            return Ok(path.clone());
        }
        let key = self
            .shapes
            .objects(shape, sh_iri!("path"))
            .into_iter()
            .next();
        let plan = if let Some(key) = key {
            let rendered = path::render(self.shapes, &key, 32)?;
            let query = (!rendered.starts_with('<'))
                .then(|| format!("SELECT ?this ?v WHERE {{ ?this {rendered} ?v }}"));
            Some(Rc::new(PreparedPath {
                key,
                rendered,
                query,
                nullable: Cell::new(None),
            }))
        } else {
            None
        };
        self.queries.check()?;
        self.paths.insert(shape.to_owned(), plan.clone());
        Ok(plan)
    }) && route!(s, "Composed::evaluate_inner", {
        if self
            .shapes
            .objects(shape, sh_iri!("deactivated"))
            .iter()
            .any(|t| value(t) == "true")
        {
            return Ok(vec![]);
        }
        let prepared_path = self.prepare_path(shape)?;
        let path = prepared_path.as_ref().map(|plan| plan.rendered.as_str());
        let mut values = if let Some(plan) = &prepared_path {
            if let Some(query) = &plan.query {
                self.queries
                    .select_focus(query, focus)?
                    .into_iter()
                    .filter_map(|row| row.get("v").map(ToString::to_string))
                    .collect::<BTreeSet<_>>()
            } else {
                // Preserve the SELECT ?this ?v budget of the general path
                // evaluator when taking this indexed IRI-path fast path.
                let mut values = BTreeSet::new();
                let mut bytes = 0usize;
                self.data
                    .visit_objects(focus, &plan.rendered, self.queries.scope(), |value| {
                        bytes = bytes.saturating_add(focus.len().saturating_add(value.len()));
                        ensure!(
                            values.len() < 4096 && bytes <= 1024 * 1024,
                            ShaclBudgetExceeded("SHACL SELECT result budget exceeded")
                        );
                        values.insert(value.to_owned());
                        Ok(())
                    })?;
                values
            }
        } else {
            BTreeSet::from([focus.to_owned()])
        };
        if values.is_empty()
            && let Some(plan) = &prepared_path
            && !plan.key.starts_with('<')
            && plan.allows_empty(self.shapes, self.queries)?
        {
            ensure!(
                focus.len().saturating_mul(2) <= 1024 * 1024,
                ShaclBudgetExceeded("SHACL SELECT result budget exceeded")
            );
            values.insert(focus.to_owned());
        }
        if !self.schemas.contains_key(shape) {
            let delegated = [
                "property",
                "hasValue",
                "languageIn",
                "equals",
                "disjoint",
                "lessThan",
                "lessThanOrEquals",
                "node",
                "not",
                "or",
                "and",
                "xone",
                "sparql",
                "qualifiedValueShape",
                "qualifiedMinCount",
                "qualifiedMaxCount",
                "qualifiedValueShapesDisjoint",
            ];
            let compile = || {
                let targets = TARGETS.map(|p| iri(&format!("{SH}{p}")));
                let delegated = delegated.map(|p| iri(&format!("{SH}{p}")));
                let mut rows = Vec::new();
                visit_shape_rows(
                    self.shapes,
                    self.reachable,
                    || self.queries.check(),
                    |t| {
                        if !targets.iter().chain(&delegated).any(|p| t[1] == p.as_str()) {
                            charge_native(self.queries.scope(), NativeShaclStage::Graph, 1)?;
                            rows.push(t.map(str::to_owned));
                        }
                        Ok(())
                    },
                )?;
                let mut graph = Graph {
                    triples: rows.into_iter().collect(),
                };
                graph.triples.insert([
                    shape.into(),
                    iri(&format!("{RDF}type")),
                    iri(&format!(
                        "{SH}{}",
                        if path.is_some() {
                            "PropertyShape"
                        } else {
                            "NodeShape"
                        }
                    )),
                ]);
                if self
                    .shapes
                    .objects(shape, sh_iri!("closed"))
                    .iter()
                    .any(|v| value(v) == "true")
                {
                    for child in self.shapes.objects(shape, sh_iri!("property")) {
                        graph
                            .triples
                            .retain(|t| t[0] != child || t[1] == iri(&format!("{SH}path")));
                        graph
                            .triples
                            .insert([shape.into(), iri(&format!("{SH}property")), child]);
                    }
                }
                self.queries.check()?;
                charge_native(
                    self.queries.scope(),
                    NativeShaclStage::Graph,
                    graph.triples.len(),
                )?;
                let schema = SchemaIR::from_str(
                    &graph.nt(),
                    &RDFFormat::NTriples,
                    None,
                    &ReaderMode::default(),
                )
                .map_err(|e| anyhow::anyhow!("SHACL compilation failed: {e}"))
                .and_then(native_schema)?;
                self.queries.check()?;
                Ok(schema)
            };
            let schema = if let Some(cache) = self.schema_cache {
                cache.get_or_compile(
                    &self.schema_configuration,
                    shape,
                    self.queries.scope(),
                    compile,
                )?
            } else {
                Arc::new(compile()?)
            };
            let label = schema
                .iter()
                .find(|(id, _)| {
                    let text = id.to_string();
                    text == shape || text == value(shape)
                })
                .map(|(id, _)| id)
                .ok_or_else(|| anyhow::anyhow!("compiled SHACL shape unavailable"))?;
            let index = schema.get_shape_idx(label).expect("enumerated shape label");
            self.schemas.insert(shape.to_owned(), (schema, index, None));
        }
        let (schema, index, runner) = self.schemas.get_mut(shape).expect("prepared shape");
        let compiled = schema.get_shape_from_idx(index).expect("prepared shape index");
        let mut violations = evaluation::native(
            compiled.closed(),
            !compiled.components().is_empty(),
            !compiled.property_shapes().is_empty(),
            focus,
            |focus: &str| -> Result<Vec<Value>> {
                let term = native_term(focus)?;
                let scope = self.queries.scope();
                let singleton = values.first().filter(|v| {
                    scope.is_none()
                        && path.is_some()
                        && values.len() == 1
                        && matches!(term, oxrdf::Term::NamedNode(_) | oxrdf::Term::BlankNode(_))
                        && shape.len() <= 256 && v.len() <= 256
                });
                if let Some(v) = singleton
                    && self.singleton_passes.get(shape).is_some_and(|set| set.contains(v))
                {
                    return Ok(Vec::new());
                }
                let local = if self.native_cache.is_some_and(|cache| cache.get().is_none())
                    && matches!(self.data, ValidationData::Pack { .. })
                {
                    let embedded = match self.data {
                        ValidationData::Pack {
                            pack,
                            graph: GraphSource::Embedded(_),
                        } => Some(*pack),
                        _ => None,
                    };
                    charge_native(scope, NativeShaclStage::Graph, values.len())?;
                    value_graph(compiled, &term, path, &values, embedded, scope, || {
                        crate::rdf_graph::check_scope(scope)
                    })?
                } else {
                    None
                };
                let report = if let Some(projection) = local {
                    let rows = validate_projected(compiled, projection, term, schema, scope, || {
                        crate::rdf_graph::check_scope(scope)
                    })?;
                    if rows.is_empty()
                        && self.singleton_count < 2048
                        && let Some(v) = singleton
                        && !compiled.components().iter().any(|c| {
                            matches!(c, shacl_ir::compiled::component_ir::ComponentIR::Class(_))
                        })
                    {
                        self.singleton_passes.entry(shape.to_owned()).or_default().insert(v.clone());
                        self.singleton_count += 1;
                    }
                    rows
                } else {
                    let native = if let Some(cache) = self.native_cache {
                        cache.get_or_build(scope, || native_graph(self.data, scope))?
                    } else {
                        if self.native.is_none() {
                            self.native = Some(native_graph(self.data, scope)?);
                        }
                        self.native.as_ref().expect("prepared native graph")
                    };
                    let targets = FocusNodes::single(term);
                    let runner = runner.get_or_insert_with(NativeEngine::new);
                    if let Some(scope) = scope {
                        if compiled.closed() {
                            charge_native(Some(scope), NativeShaclStage::Constraint, 1)?;
                        }
                        let mut metered = NativeMeter { runner, scope };
                        compiled.validate(
                            native,
                            &mut metered,
                            Some(&targets),
                            Some(compiled),
                            schema,
                        )
                    } else {
                        compiled.validate(native, runner, Some(&targets), Some(compiled), schema)
                    }
                    .map_err(|e| anyhow::anyhow!("SHACL execution failed: {e}"))?
                };
                native_rows(shape, focus, path, &values, &report, scope, || {
                    crate::rdf_graph::check_scope(scope)
                })
            },
        )?;
        ..;
        let violation = |component: &str| {
            json!({
                "focus_node": value(focus),
                "focus_term": focus,
                "path": path,
                "message": message,
                "source_shape": value(shape),
                "source_constraint_component": format!("{SH}{component}"),
                "shape_ref": value(shape)
            })
        };
        violations.extend(original_values(
            self.data,
            compiled,
            &values,
            self.queries.scope(),
            violation,
        )?);
        violations.extend(self.pairs(shape, focus, &values, violation)?);
        violations.extend(language_values(
            self.shapes,
            shape,
            &values,
            self.queries.scope(),
            violation,
        )?);
        ..;
        if !self.without_custom_constraints.contains(shape) {
            let mut applies = false;
            for component in self
                .shapes
                .subjects(&iri(&format!("{RDF}type")), sh_iri!("ConstraintComponent"))
            {
                for mut bindings in parameter_bindings(self.shapes, &component, shape, false)? {
                    applies = true;
                    evaluation::scope(&mut bindings, focus, shape);
                    let validators = self.shapes.objects(&component, sh_iri!("validator"));
                    ensure!(
                        !validators.is_empty(),
                        "SHACL custom constraint validator is missing"
                    );
                    for validator in &validators {
                        let ask = self.shapes.objects(validator, sh_iri!("ask"));
                        let select = self.shapes.objects(validator, sh_iri!("select"));
                        let form =
                            constraints::declaration(ask.len(), select.len()).ok_or_else(|| {
                                anyhow::anyhow!("SHACL validator must declare one ASK or SELECT")
                            })?;
                        let text =
                            value(ask.iter().chain(select.iter()).next().expect("one query"));
                        let text = prefixed_query(self.shapes, validator, &text)?;
                        let text = crate::query::shacl_path(&text, path)?;
                        for node in &values {
                            if let Some(report) = evaluation::check(
                                &api,
                                &mut bindings,
                                form,
                                &text,
                                &component,
                                node,
                            )? {
                                violations.push(report);
                            }
                        }
                    }
                }
            }
            if !applies {
                self.queries.check()?;
                self.without_custom_constraints.insert(shape.to_owned());
            }
        }
        for child in self.shapes.objects(shape, sh_iri!("property")) {
            for node in &values {
                let start = violations.len();
                violations.extend(self.evaluate(&child, node)?);
                // A cached child can be reached from different target nodes.
                // Annotate this visit only, leaving the cached result reusable.
                if node != focus {
                    for row in &mut violations[start..] {
                        let via = row
                            .as_object_mut()
                            .expect("violation object")
                            .entry("via")
                            .or_insert_with(|| json!([]));
                        via.as_array_mut().expect("parent visits").push(json!({
                            "shape_term": shape, "focus_term": focus
                        }));
                    }
                }
            }
        }
        // Keep the parent focus and the actual value separate through report deduplication.
        let value_violation = |component: &str, node: &str| {
            let mut row = violation(component);
            row["value"] = json!(value(node));
            row["value_term"] = json!(node);
            row
        };
        for child in self.shapes.objects(shape, sh_iri!("node")) {
            for node in &values {
                if !self.conforms(&child, node)? {
                    violations.push(value_violation("NodeConstraintComponent", node));
                }
            }
        }
        for child in self.shapes.objects(shape, sh_iri!("not")) {
            for node in &values {
                if self.conforms(&child, node)? {
                    violations.push(value_violation("NotConstraintComponent", node));
                }
            }
        }
        for (local, component, kind) in [
            ("or", "OrConstraintComponent", Logical::Any),
            ("and", "AndConstraintComponent", Logical::All),
            ("xone", "XoneConstraintComponent", Logical::ExactlyOne),
        ] {
            let predicate = iri(&format!("{SH}{local}"));
            for head in self.shapes.object_terms(shape, &predicate) {
                let children = rdf_list(self.shapes, head)?;
                for node in &values {
                    if !constraints::combine(kind, &children, &mut |child: &&str| {
                        self.conforms(child, node)
                    })? {
                        violations.push(value_violation(component, node));
                    }
                }
            }
        }
        for child in self.shapes.objects(shape, sh_iri!("qualifiedValueShape")) {
            let mut siblings = BTreeSet::new();
            if self
                .shapes
                .objects(shape, sh_iri!("qualifiedValueShapesDisjoint"))
                .iter()
                .any(|t| value(t) == "true")
            {
                for parent in self.shapes.subjects(&iri(&format!("{SH}property")), shape) {
                    for property in self.shapes.objects(&parent, &iri(&format!("{SH}property"))) {
                        siblings.extend(
                            self.shapes
                                .objects(&property, &iri(&format!("{SH}qualifiedValueShape"))),
                        );
                    }
                }
                siblings.remove(&child);
            }
            let siblings: Vec<_> = siblings.into_iter().collect();
            let mut count = 0;
            for node in &values {
                let passed = self.conforms(&child, node)?;
                if constraints::qualifies(passed, &siblings, |sibling: &String| {
                    self.conforms(sibling, node)
                })? {
                    count += 1u64;
                }
            }
            for (local, component) in [
                ("qualifiedMinCount", "QualifiedMinCountConstraintComponent"),
                ("qualifiedMaxCount", "QualifiedMaxCountConstraintComponent"),
            ] {
                for bound in self.shapes.objects(shape, &iri(&format!("{SH}{local}"))) {
                    let bound = value(&bound).parse::<u64>()?;
                    if constraints::outside(local == "qualifiedMinCount", count, bound) {
                        violations.push(violation(component));
                    }
                }
            }
        }
        ensure!(
            violations.len() <= self.work_budget,
            ShaclBudgetExceeded("SHACL report budget exceeded")
        );
        Ok(violations)
    }) && route!(s, "distinct_report_visits", {
        let [group] = groups else {
            return Ok(false);
        };
        let simple = |shape: &str| {
            [
                sh_iri!("node"),
                sh_iri!("not"),
                sh_iri!("and"),
                sh_iri!("or"),
                sh_iri!("xone"),
                sh_iri!("qualifiedValueShape"),
            ]
            .into_iter()
            .all(|predicate| shapes.object_terms(shape, predicate).next().is_none())
        };
        if group.nodes.len() < 2
            || shapes
                .object_terms(&group.shape, sh_iri!("path"))
                .next()
                .is_some()
            || !simple(&group.shape)
        {
            return Ok(false);
        }
        for child in shapes.object_terms(&group.shape, sh_iri!("property")) {
            check()?;
            if shapes
                .object_terms(child, sh_iri!("property"))
                .next()
                .is_some()
                || !simple(child)
            {
                return Ok(false);
            }
        }
        check()?;
        Ok(true)
    }) && route!(s, "validate_composed", {
        ..;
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
        ..;
    })
}

pub fn extract() {
    let mut e = read("src/engine.rs");
    // The inventory audit removes one body in memory. A route that does
    // not actually depend on the registered method would stay green.
    if let Some(omit) = std::env::args().nth(2) {
        let name = format!("OntologyEngine::{omit}");
        assert!(e.remove(&name).is_some(), "missing method {name}");
    }
    let c = read("crates/compiler/src/v4.rs");
    let m = read("crates/compiler/src/v4_materialize.rs");
    let p = read("crates/pack/src/v4.rs");
    let a = read("src/artifact.rs");
    let q = read("src/query.rs");
    let r = read("crates/reasoner/src/v4.rs");
    let s = read("src/shacl.rs");
    let prepare = prepare(&e, &c);
    let materialize = expansion_and_sources(&m) && materialize(&m, &p, &c);
    let controlled = &read("src/engine/controlled.rs");
    let save = save(&e, &r, &p, controlled);
    let load = load(&e, &a, &p);
    let dataset = dataset(&e, &r);
    let query = query(&e, &q, &r);
    let derived = derived_pass() && derived(&e, &q, &r);
    let validate = validate(&e, &s)
        && shape_reads(&read("src/shacl/shapes.rs"))
        && validation_graph(&read("src/rdf_graph.rs"), &r, &q)
        && request_visits(&s)
        && native_report_rows(&s)
        && check(&s, "charge_native", parse_quote!({
            if let Some(scope) = scope {
                scope.charge_native_shacl(stage, amount)?;
            }
            Ok(())
        }))
        && route!(controlled, "validate", {
            Scope::run(options, |scope| {
                validate_in_scope(
                    engine,
                    shapes,
                    selected_shapes,
                    focus_node,
                    max_depth,
                    scope,
                )
            })
        })
        && route!(controlled, "validate_with_runtime_limits", {
            Scope::run_with_limits(options, |scope| {
                validate_in_scope(
                    engine,
                    shapes,
                    selected_shapes,
                    focus_node,
                    max_depth,
                    scope,
                )
            })
        })
        && route!(controlled, "validate_in_scope", {
            let report = engine.validate_in_scope::<crate::shacl::WireViolation>(
                shapes,
                selected_shapes,
                focus_node,
                max_depth,
                Some(scope),
            )?;
            scope.encode_json(&report)
        });
    println!("import src.engine.routes\nnamespace Api\ndef extracted : Routes := {{
        prepare := {prepare}, materialize := {materialize}, save := {save}, load := {load},
        query := {query}, dataset := {dataset}, derived := {derived}, validate := {validate} }}\nend Api");
}
