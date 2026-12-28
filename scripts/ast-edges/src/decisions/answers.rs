use super::*;

pub(super) fn extract() {
    let file = "vendor/spareval/src/expression.rs";
    fixed(
        file,
        "integer_value",
        r##"{
    match term {
        ExpressionTerm::IntegerLiteral(value) => value.to_string().parse().ok(),
        ExpressionTerm::OtherTypedLiteral { value, datatype } => {
            let n: BigInt = value.parse().ok()?;
            match datatype
                .as_str()
                .strip_prefix("http://www.w3.org/2001/XMLSchema#")?
            {
                "integer" => Some(n),
                "nonNegativeInteger" if n >= BigInt::from(0) => Some(n),
                "positiveInteger" if n > BigInt::from(0) => Some(n),
                "nonPositiveInteger" if n <= BigInt::from(0) => Some(n),
                "negativeInteger" if n < BigInt::from(0) => Some(n),
                _ => None,
            }
        }
        _ => None,
    }
}"##,
    );
    let b = body(file, "integer_value");
    let s = Sites::new(&b);
    let branches = unique(
        s.exprs.iter().filter_map(|e| match e {
            Expr::Match(m) if m.arms.len() == 6 => Some(&m.arms),
            _ => None,
        }),
        "xsd:integer facets",
    );
    for branch in branches.iter().take(5) {
        let syn::Pat::Lit(l) = &branch.pat else {
            panic!()
        };
        let Lit::Str(n) = &l.lit else { panic!() };
        assert_eq!(*branch.body, parse_quote!(Some(n)));
        let name = n.value();
        assert!(matches!(
            name.as_str(),
            "integer"
                | "positiveInteger"
                | "negativeInteger"
                | "nonPositiveInteger"
                | "nonNegativeInteger"
        ));
        let fallback = parse_quote!(true);
        let test = branch.guard.as_ref().map_or(&fallback, |g| &*g.1);
        emit(
            &format!("{name} (n : Int)"),
            test,
            &[(parse_quote!(n), "n"), (parse_quote!(BigInt::from(0)), "0")],
        );
    }
    fixed(
        file,
        "integer_term",
        r##"{
    let text = value.to_string();
    if let Ok(value) = text.parse::<Integer>() {
        ExpressionTerm::IntegerLiteral(value)
    } else {
        ExpressionTerm::OtherTypedLiteral {
            value: text,
            datatype: xsd::INTEGER.into(),
        }
    }
}"##,
    );

    let b = body(file, "equals");
    Sites::new(&b).sequence(parse_quote!({
        if let (Some(a), Some(b)) = (integer_value(a), integer_value(b)) {
            return Some(a == b);
        }
    }));
    let b = body(file, "partial_cmp_literals");
    Sites::new(&b).sequence(parse_quote!({
        if let (Some(a), Some(b)) = (integer_value(a), integer_value(b)) {
            return Some(a.cmp(&b));
        }
    }));
    let file = "src/query.rs";
    fixed(
        file,
        "tokens",
        r##"{
    let b = text.as_bytes();
    let mut i = 0;
    let mut result = vec![];
    while i < b.len() {
        if b[i] == b'\\' && b.get(i + 1).is_some_and(u8::is_ascii_punctuation) {
            i += 2;
            continue;
        }
        if b[i] == b'#' {
            while i < b.len() && !request::comment_end(b[i]) {
                i += 1;
            }
            continue;
        }
        if b[i] == b'\'' || b[i] == b'"' {
            let q = b[i];
            let n = if i + 2 < b.len() && b[i + 1] == q && b[i + 2] == q {
                3
            } else {
                1
            };
            i += n;
            while i < b.len() {
                if b[i] == b'\\' {
                    i = (i + 2).min(b.len());
                } else if b[i..].starts_with(&[q; 3][..n]) {
                    i += n;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if b[i] == b'<'
            && let Some(n) = request::iri_end(&b[i + 1..])
        {
            i += n + 2;
            continue;
        }
        let start = i;
        if b[i] == b'?' || b[i] == b'$' || b[i].is_ascii_alphabetic() || b[i] == b'_' {
            i += 1;
            while i < b.len() {
                if b[i].is_ascii_alphanumeric() || b[i] == b'_' {
                    i += 1;
                } else if b[i] >= 128 {
                    i += text[i..]
                        .chars()
                        .next()
                        .expect("UTF-8 character")
                        .len_utf8();
                } else {
                    break;
                }
            }
        } else if b"{}()".contains(&b[i]) {
            i += 1;
        } else {
            i += 1;
            continue;
        }
        result.push(Token {
            word: &text[start..i],
            start,
            end: i,
        });
    }
    result
}"##,
    );

    fixed(file, "shacl_path", r##"{
    let mut matches = tokens(text)
        .into_iter()
        .filter(|t| t.word == "$PATH" || t.word == "?PATH");
    let Some(first) = matches.next() else {
        return Ok(text.to_owned());
    };
    let path = path.context("SHACL PATH requires a PropertyShape path")?;
    let mut output = String::with_capacity(text.len());
    let mut copied = 0;
    for token in std::iter::once(first).chain(matches) {
        output.push_str(&text[copied..token.start]);
        output.push_str(path);
        copied = token.end;
    }
    output.push_str(&text[copied..]);
    Ok(output)
}"##);

    fixed(
        file,
        "expose_bindings",
        r##"{
    use spargebra::algebra::GraphPattern;
    fn projection(pattern: &mut GraphPattern) -> Result<&mut Vec<oxrdf::Variable>> {
        match pattern {
            GraphPattern::Project { variables, .. } => Ok(variables),
            GraphPattern::OrderBy { inner, .. }
            | GraphPattern::Slice { inner, .. }
            | GraphPattern::Distinct { inner }
            | GraphPattern::Reduced { inner } => projection(inner),
            _ => anyhow::bail!("SELECT projection is unavailable"),
        }
    }
    let (pattern, is_select) = match query {
        spargebra::Query::Select { pattern, .. } => (pattern, true),
        spargebra::Query::Ask { pattern, .. } => (pattern, false),
        _ => return Ok(None),
    };
    let variables = projection(pattern)?;
    let original = is_select.then(|| variables.iter().map(|v| v.as_str().to_owned()).collect());
    const INDEX_THRESHOLD: usize = 64;
    let many_names = names.size_hint().0 >= INDEX_THRESHOLD;
    let mut index = None;
    for name in names {
        let variable = oxrdf::Variable::new(name)?;
        if many_names && index.is_none() && variables.len() >= INDEX_THRESHOLD {
            index = Some(
                variables
                    .iter()
                    .cloned()
                    .collect::<std::collections::HashSet<_>>(),
            );
        }
        let added = match &mut index {
            Some(index) => index.insert(variable.clone()),
            None => !variables.contains(&variable),
        };
        if added {
            variables.push(variable);
        }
    }
    Ok(original)
}"##,
    );
    fixed(
        file,
        "Option::restrict",
        r##"{
        if self.as_ref().is_some_and(|variable| !keep.contains(variable)) {
            *self = None;
        }
        Ok(())
    }"##,
    );
    fixed(
        file,
        "Token::qualified",
        r##"{
        source.as_bytes().get(self.start.wrapping_sub(1)) == Some(&b':')
    }"##,
    );
    fixed(
        file,
        "local",
        r##"{
    let parsed = spargebra::SparqlParser::new().parse_query(text)?;
    if !request::local_tokens(text, &tokens(text)) {
        let expanded = parsed.to_string();
        ensure!(
            request::local_tokens(expanded.as_str(), &tokens(&expanded)),
            "external query I/O is disabled"
        );
    }
    let kind = match parsed {
        spargebra::Query::Select { .. } => request::Kind::Select,
        spargebra::Query::Construct { .. } => request::Kind::Construct,
        spargebra::Query::Ask { .. } => request::Kind::Ask,
        spargebra::Query::Describe { .. } => request::Kind::Describe,
    };
    ensure!(
        request::accepted(mode, kind, parsed.dataset().is_some()),
        "{message}"
    );
    Ok(parsed)
}"##,
    );

    let file = "crates/reasoner/src/parameters.rs";
    fixed(
        file,
        "Slots::parse",
        r##"{
        table
            .rows
            .iter()
            .map(|row| {
                row.iter()
                    .map(|cell| cell.as_ref().map(Parameter::term).transpose())
                    .collect()
            })
            .collect()
    }"##,
    );
    fixed(
        file,
        "Slots::template",
        r##"{
        self.cells(&mut slot)?;
        Ok(slot)
    }"##,
    );
    fixed(
        file,
        "Slots::lookup",
        r##"{
        let Some(name) = node.as_str().strip_prefix("urn:ontokiln:param:") else {
            return Ok(None);
        };
        let Some(value) = self.params.get(name) else {
            bail!("missing template parameter {name}")
        };
        self.used.insert(name.into());
        Ok(Some(value.term()?))
    }"##,
    );
    fixed(
        file,
        "Slots::cell",
        r##"{
        if let GroundTerm::NamedNode(n) = cell
            && let Some(v) = self.lookup(n)?
        {
            *cell = v;
        }
        Ok(())
    }"##,
    );

    let b = body(
        "vendor/spareval/src/eval.rs",
        "SimpleEvaluator::build_graph_pattern_evaluator",
    );
    let s = Sites::new(&b);
    s.sequence(parse_quote!({
        let right = Rc::clone(&right);
        let control = control.clone();
        Box::new(left(from).flat_map(move |t| match t {
            Ok(_) if control.step(Work::JoinCandidate).is_err() => {
                Box::new(once(Err(QueryEvaluationError::Cancelled)))
            }
            Ok(t) => right(t),
            Err(e) => Box::new(once(Err(e))),
        }))
    }));
    println!(
        "def correlate {{α β : Type}} (xs : List α) (right : α → List β) :=
  xs.flatMap fun x => right x"
    );
    let file = "crates/reasoner/src/v4.rs";
    fixed(
        file,
        "EngineV4::execute_bound_overlay",
        r##"{
        self.with_bound_overlay(query, view, bindings, added, |results| {
            let mut output = Vec::new();
            let serializer = QueryResultsSerializer::from_format(QueryResultsFormat::Json);
            match results {
                QueryResults::Boolean(value) => {
                    serializer.serialize_boolean_to_writer(&mut output, value)?;
                }
                QueryResults::Solutions(solutions) => {
                    let mut writer = serializer.serialize_solutions_to_writer(
                        &mut output,
                        solutions.variables().to_vec(),
                    )?;
                    for solution in solutions {
                        writer.serialize(&solution?)?;
                    }
                    writer.finish()?;
                }
                QueryResults::Graph(triples) => {
                    for triple in triples {
                        writeln!(output, "{} .", triple?)?;
                    }
                }
            }
            Ok(output)
        })
    }"##,
    );
    fixed(
        file,
        "EngineV4::visit_results",
        r##"{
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
    }"##,
    );
    fixed(
        file,
        "EngineV4::visit_bound_overlay",
        r##"{
        self.with_bound_overlay(query, view, bindings, added, |results| {
            Self::visit_results(results, visit)
        })
    }"##,
    );
    fixed(
        file,
        "EngineV4::select_or_ask",
        r##"{
        let query = SparqlParser::new().parse_query(text)?;
        ensure!(
            matches!(query, Query::Select { .. } | Query::Ask { .. }),
            "Pack v4 query requires SELECT or ASK"
        );
        self.execute(&query, view)
    }"##,
    );

    let b = body(file, "EngineV4::visit_results");
    emit(
        "rdfRow (subject predicate : Bool)",
        Sites::new(&b)
            .ensure("INVALID_QUERY|derived query returned an invalid RDF subject or predicate"),
        &[
            (
                parse_quote!(matches!(s, Term::NamedNode(_) | Term::BlankNode(_))),
                "subject",
            ),
            (parse_quote!(matches!(p, Term::NamedNode(_))), "predicate"),
        ],
    );
    let b = body("src/engine.rs", "OntologyEngine::derive_overlay");
    let s = Sites::new(&b);
    s.sequence(
        syn::parse_str::<Block>(
            r##"{                        match charge_derived(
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
 }"##,
        )
        .unwrap(),
    );
    s.sequence(
        syn::parse_str::<Block>(
            r##"{                    match scope {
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
 }"##,
        )
        .unwrap(),
    );
    println!(
        "def stageCounts (visited previous size known : Nat) := (visited-previous, size-known)"
    );
}
