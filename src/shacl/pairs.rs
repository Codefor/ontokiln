//! SHACL Core §4.5. Rudof 0.2.12 can panic comparing unlike literals.
//! Keep set membership on RDF terms and delegate ordering to SPARQL.
use super::*;
use anyhow::Context;

impl Composed<'_, '_, '_> {
    pub(super) fn pairs(
        &self,
        shape: &str,
        focus: &str,
        values: &BTreeSet<String>,
        violation: impl Fn(&str) -> Value,
    ) -> Result<Vec<Value>> {
        let mut rows = Vec::new();
        let mut count = 0;
        let mut bytes = 0usize;
        for (name, key, component, query) in [
            (
                "equals",
                sh_iri!("equals"),
                "EqualsConstraintComponent",
                None,
            ),
            (
                "disjoint",
                sh_iri!("disjoint"),
                "DisjointConstraintComponent",
                None,
            ),
            (
                "lessThan",
                sh_iri!("lessThan"),
                "LessThanConstraintComponent",
                Some("ASK { FILTER (isLiteral(?left) && isLiteral(?right) && ?left < ?right) }"),
            ),
            (
                "lessThanOrEquals",
                sh_iri!("lessThanOrEquals"),
                "LessThanOrEqualsConstraintComponent",
                Some("ASK { FILTER (isLiteral(?left) && isLiteral(?right) && ?left <= ?right) }"),
            ),
        ] {
            for predicate in self.shapes.object_terms(shape, key) {
                ensure!(
                    predicate.parse::<oxrdf::NamedNode>().is_ok(),
                    "sh:{name} requires an IRI"
                );
                let mut emit = |node: &str, other: Option<&str>| {
                    let mut row = with_value(violation(component), node);
                    // Preserve both the parameter and the second operand through
                    // report deduplication, even if their display names coincide.
                    row["compared_property"] = json!(predicate);
                    if let Some(term) = other {
                        row["compared_term"] = json!(term);
                    }
                    rows.push(row);
                };
                // Apply the SELECT row and byte limits to the work for this
                // shape/focus, including successful comparisons, before evaluating.
                let mut charge = |left: &str, right: &str| -> Result<()> {
                    count += 1;
                    for term in [focus, predicate, left, right] {
                        bytes = bytes.saturating_add(term.len());
                    }
                    ensure!(
                        count <= 4096 && bytes <= 1024 * 1024,
                        ShaclBudgetExceeded("SHACL property pair budget exceeded")
                    );
                    Ok(())
                };
                if query.is_some() {
                    ensure!(
                        self.shapes
                            .object_terms(shape, sh_iri!("path"))
                            .next()
                            .is_some(),
                        "sh:{name} requires a property shape"
                    );
                    if values.is_empty() {
                        continue;
                    }
                }
                // Keep only the distinct objects. Check the product before
                // evaluating any SPARQL or allocating any comparison results.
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
                if let Some(ask) = query {
                    if others.is_empty() {
                        continue;
                    }
                    // Scalar FILTERs never need the full validation dataset.
                    let empty = Graph::default();
                    let queries = empty.prepare_queries()?;
                    for left in values {
                        for right in &others {
                            let bindings = BTreeMap::from([
                                ("left".into(), left.clone()),
                                ("right".into(), right.clone()),
                            ]);
                            // FILTER discards false and type errors. Query execution
                            // errors still abort the entire validation.
                            if !queries
                                .query_bindings(ask, &bindings)?
                                .0
                                .context("SHACL comparison requires ASK")?
                            {
                                emit(left, Some(right));
                            }
                        }
                    }
                } else if name == "equals" {
                    for node in values.symmetric_difference(&others) {
                        if !others.contains(node) {
                            charge(node, "")?;
                        }
                        emit(node, None);
                    }
                } else {
                    for node in values.intersection(&others) {
                        emit(node, None);
                    }
                }
            }
        }
        Ok(rows)
    }
}
