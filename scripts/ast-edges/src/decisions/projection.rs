use super::*;

pub(super) fn extract() {
    let b = body(
        "crates/compiler/src/v4_projection.rs",
        "PreparedSources::project",
    );
    let s = Sites::new(&b);
    emit(
        "skipPair (selected member : Bool)",
        unique(
            s.exprs.iter().filter_map(|e| match e {
                Expr::If(c)
                    if c.then_branch
                        == parse_quote!({
                            continue;
                        })
                        && matches!(&*c.cond,Expr::Binary(x) if matches!(x.op,BinOp::And(_))) =>
                {
                    Some(&*c.cond)
                }
                _ => None,
            }),
            "pair filter",
        ),
        &[
            (parse_quote!(selected), "selected"),
            (parse_quote!(all_members.contains(subject)), "member"),
        ],
    );
    emit(
        "positive (n : Nat)",
        s.ensure("source projection budget must be positive"),
        &[(parse_quote!(max_items), "n")],
    );
    emit(
        "termCount (n : Nat)",
        s.ensure("source projection term ID space exhausted"),
        &[
            (parse_quote!(words.len()), "n"),
            (parse_quote!(u32::MAX as usize), "4294967295"),
        ],
    );
    emit(
        "fallback (selected : Bool)",
        s.lambda(parse_quote!(first_relations), "retain"),
        &[(
            parse_quote!(selected_subjects.contains(pair[0])),
            "selected",
        )],
    );
    s.sequence(
        syn::parse_str::<Block>(
            r##"{
let collect_types = |(doc, source): (usize, &super::ParsedSource)| {
        let mut result = HashMap::<usize, HashSet<&LocalTermRef<'_>>>::new();
            for [_, s, p, o] in &source.quads {
                if Some(*p) == rules[doc].rdf_type
                    && let Some(class) = rules[doc].type_ids.get(o)
                {
                    result
                        .entry(*class)
                        .or_default()
                    .insert(&reverse[doc][*s as usize]);
                }
            }
            result
        };

}"##,
        )
        .unwrap(),
    );
    s.sequence(
        syn::parse_str::<Block>(
            r##"{
projection.relations.entry([*s, *p]).or_insert([*s, *p, *o]);
                if selected {
                    projection.metadata.insert([*s, *p, *o]);
                }

}"##,
        )
        .unwrap(),
    );
    s.sequence(
        syn::parse_str::<Block>(
            r##"{
let related = if documents.len() == 1 {
            documents
                .iter_mut()
                .enumerate()
                .map(relate)
                .collect::<Vec<_>>()
        } else {
            documents
                .par_iter_mut()
                .enumerate()
                .map(relate)
                .collect::<Vec<_>>()
        };
        related.into_iter().collect::<Result<Vec<_>>>()?;
        let mut first_relations = HashMap::new();
        for (doc, projection) in documents.iter_mut().enumerate() {
            let terms = &reverse[doc];
            for row in &projection.metadata {
                metadata_union.insert(row.map(|id| &terms[id as usize]));
                ensure!(
                    metadata_union.len() <= max_items,
                    "SOURCE_PROJECTION_BUDGET_EXCEEDED"
                );
            }
            for (pair, row) in std::mem::take(&mut projection.relations) {
                first_relations
                    .entry(pair.map(|id| &terms[id as usize]))
                    .or_insert((doc, row));
                ensure!(
                    first_relations.len() <= max_items,
                    "SOURCE_PROJECTION_BUDGET_EXCEEDED"
                );
            }
        }

}"##,
        )
        .unwrap(),
    );
    s.sequence(
        syn::parse_str::<Block>(
            r##"{
let mut used = all_members;
        for (doc, projection) in documents.iter().enumerate() {
            for row in &projection.metadata {
                used.extend(row.map(|id| &reverse[doc][id as usize]));
            }
        }
        for (doc, row) in first_relations.values() {
            used.extend(row.map(|id| &reverse[*doc][id as usize]));
        }
        let mut words = used
            .into_iter()
            .map(|term| (term.as_term().to_string(), term))
            .collect::<Vec<_>>();
        if self.parsed_sources.len() == 1 {
            words.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        } else {
            words.par_sort_unstable_by(|a, b| a.0.cmp(&b.0));
        }

}"##,
        )
        .unwrap(),
    );
    s.sequence(
        syn::parse_str::<Block>(
            r##"{
let ids = words
            .iter()
            .enumerate()
            .map(|(id, (_, term))| (*term, id as u32))
            .collect::<HashMap<_, _>>();
        let triple = |doc: usize, row: [u32; 3]| row.map(|id| ids[&reverse[doc][id as usize]]);
        let documents = documents
            .into_iter()
            .enumerate()
            .map(|(doc, projection)| {
                let mut members = projection
                    .members
                    .into_iter()
                    .map(|id| ids[&reverse[doc][id as usize]])
                    .collect::<Vec<_>>();
                members.sort_unstable();
                let mut metadata = projection
                    .metadata
                    .into_iter()
                    .map(|row| triple(doc, row))
                    .collect::<Vec<_>>();
                metadata.sort_unstable();
                ProjectionDocument {
                    document: self.parsed_sources[doc].document.clone(),
                    members,
                    metadata,
                }
            })
            .collect();
        let mut direct = first_relations
            .into_values()
            .map(|(doc, row)| ProjectionStatement {
                document: doc as u32,
                triple: triple(doc, row),
            })
            .collect::<Vec<_>>();
        direct.sort_unstable_by_key(|row| (row.document, row.triple));
        let mut selected_subjects = selected_subjects
            .into_iter()
            .map(|term| ids[term])
            .collect::<Vec<_>>();
        selected_subjects.sort_unstable();
        let terms = words
            .into_iter()
            .map(|(_, term)| {
                #[allow(unreachable_patterns)]
                Ok(match term.as_term() {
                    TermRef::NamedNode(value) => SourceTerm::NamedNode {
                        value: value.as_str().into(),
                    },
                    TermRef::BlankNode(value) => SourceTerm::BlankNode {
                        value: value.as_str().into(),
                    },
                    TermRef::Literal(value) => SourceTerm::Literal {
                        value: value.value().into(),
                        language: value.language().map(str::to_owned),
                        datatype: value.datatype().as_str().into(),
                        direction: value.direction().map(|direction| direction.to_string()),
                    },
                    _ => anyhow::bail!("quoted triples are not supported in source projection"),
                })
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(SourceProjection {
            terms,
            documents,
            selected_subjects,
            direct,
        })

}"##,
        )
        .unwrap(),
    );
    s.sequence(parse_quote!({
        if flags & MEMBER != 0 && matches!(terms[*s as usize], LocalTermRef::Named(_)) {
            result.members.insert(*s);
        }
    }));
}
