//! Project the final Pack validation order and the steady-state checkpoints.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let pack = "crates/pack/src/v4.rs";
    let validation = "crates/pack/src/v4/validation.rs";
    let parsed = syn::parse_file(&std::fs::read_to_string(pack).unwrap()).unwrap();
    let width = unique(parsed.items.iter().filter_map(|item| match item {
        syn::Item::Const(c) if c.ident == "VALIDATION_CHECK_ROWS" => Some(&*c.expr),
        _ => None,
    }), "Pack validation window");
    emit("validationWidth : Nat", width, &[]);
    let classify = body(pack, "TermKind::from_term");
    let Expr::Match(route) = tail(&classify) else { panic!("expected dictionary kind match"); };
    let [iri, blank, other] = route.arms.as_slice() else { panic!("expected dictionary kinds"); };
    let (iri, blank, other) = (&iri.body, &blank.body, &other.body);
    assert_eq!(classify, parse_quote!({
        match term {
            oxrdf::Term::NamedNode(_) => #iri,
            oxrdf::Term::BlankNode(_) => #blank,
            _ => #other,
        }
    }), "review {pack} dictionary kind match");
    let tag = |branch: &Expr| {
        if *branch == parse_quote!(Self::Iri) { 0 }
        else if *branch == parse_quote!(Self::Blank) { 1 }
        else if *branch == parse_quote!(Self::Other) { 2 }
        else { panic!("unknown dictionary kind"); }
    };
    println!("def dictionaryKind (code : Nat) : Nat := if code = 0 then {} else if code = 1 then {} else {}",
        tag(iri), tag(blank), tag(other));
    fixed(pack, "TermKind::is_resource", "{ matches!(self, Self::Iri | Self::Blank) }");
    println!("def dictionaryResource (kind : Nat) : Bool := decide (kind = 0 ∨ kind = 1)");
    println!("def dictionaryIri (kind : Nat) : Bool := decide (kind = 0)");
    fixed(pack, "parse_dictionary", r#"{
    use std::fmt::Write as _;
    let mut parsed = Vec::with_capacity(terms.len());
    let mut canonical = String::new();
    for stored in terms {
        if let Some(iri) = stored
            .strip_prefix('<')
            .and_then(|text| text.strip_suffix('>'))
            && !iri.contains(['>', '\\'])
            && oxrdf::NamedNodeRef::new(iri).is_ok()
        {
            parsed.push(TermKind::Iri);
            continue;
        }
        let term: oxrdf::Term = stored.parse().context("invalid Pack v4 RDF dictionary")?;
        canonical.clear();
        write!(&mut canonical, "{term}")?;
        ensure!(
            dictionary::canonical_spelling(stored.as_bytes(), canonical.as_bytes()),
            "noncanonical Pack v4 RDF term spelling"
        );
        parsed.push(TermKind::from_term(&term));
    }
    Ok(parsed)
}"#);
    fixed(pack, "PackV4::validate_with_terms", r#"{
        ensure!(
            self.metadata.semantics == "rdf-dataset-union/v1"
                && !self.metadata.profile_id.is_empty(),
            "invalid Pack v4 semantic metadata"
        );
        ensure!(
            self.quads.len() < u32::MAX as usize && self.terms.len() < u32::MAX as usize,
            "Pack v4 ID space exhausted"
        );
        for (position, pair) in self.terms.windows(2).enumerate() {
            if CHECKED && position.is_multiple_of(VALIDATION_CHECK_ROWS) {
                check()?;
            }
            ensure!(pair[0] < pair[1], "Pack v4 term order is invalid");
        }
        let owned_terms;
        let terms = if let Some(parsed) = parsed {
            parsed
        } else {
            owned_terms = parse_dictionary(&self.terms)?;
            &owned_terms
        };
        for (row, quad) in self.quads.iter().enumerate() {
            if CHECKED && row.is_multiple_of(VALIDATION_CHECK_ROWS) {
                check()?;
            }
            if row > 0 {
                ensure!(
                    self.quads[row - 1] < *quad,
                    "unsorted or duplicate Pack v4 quads"
                );
            }
            let [g, s, p, o] = *quad;
            for id in [s, p, o]
                .into_iter()
                .chain((g != DEFAULT_GRAPH).then_some(g))
            {
                ensure!((id as usize) < terms.len(), "invalid Pack v4 quad term ID");
            }
            ensure!(
                terms[s as usize].is_resource()
                    && terms[p as usize] == TermKind::Iri
                    && (g == DEFAULT_GRAPH || terms[g as usize].is_resource()),
                "invalid Pack v4 RDF quad"
            );
            if !self.is_asserted(row) {
                ensure!(
                    self.metadata.fixpoint_reached,
                    "incomplete inferred Pack v4"
                );
            }
        }
        match bitmap::check(&self.asserted, self.quads.len()) {
            bitmap::Check::Valid => {}
            bitmap::Check::Length => anyhow::bail!("invalid Pack v4 assertion bitmap"),
            bitmap::Check::Padding => anyhow::bail!("nonzero Pack v4 unused assertion bits"),
        }
        let mut seen = HashSet::new();
        for (position, document) in self.metadata.documents.iter().enumerate() {
            if CHECKED && position.is_multiple_of(VALIDATION_CHECK_ROWS) {
                check()?;
            }
            ensure!(
                !document.document_id.is_empty() && seen.insert(document.document_id.as_str()),
                "duplicate or empty Pack v4 document ID"
            );
        }
        match if CHECKED {
            validation::sources(self, check)?
        } else {
            self.provenance_integrity()
        } {
            provenance::Check::Valid => {}
            provenance::Check::Offsets => anyhow::bail!("invalid Pack v4 provenance offsets"),
            provenance::Check::Range => anyhow::bail!("invalid source range"),
            provenance::Check::InferredSources => {
                anyhow::bail!("inferred quad has asserting sources")
            }
            provenance::Check::Document => {
                anyhow::bail!("Pack v4 provenance document out of bounds")
            }
            provenance::Check::Order => anyhow::bail!("duplicate provenance source"),
        }
        match if CHECKED {
            validation::indexes(self, check)?
        } else {
            self.index_integrity()
        } {
            matching_kernel::IndexCheck::Valid => {}
            matching_kernel::IndexCheck::Length => anyhow::bail!("invalid Pack v4 index length"),
            matching_kernel::IndexCheck::RowId => anyhow::bail!("Pack v4 index ID out of bounds"),
            matching_kernel::IndexCheck::Order => {
                anyhow::bail!("duplicate or out-of-order Pack v4 index row")
            }
        }
        if CHECKED {
            check()?;
        }
        Ok(())
    }"#);
    fixed(validation, "sources", r#"{
        use provenance::Check;
        let offsets = &pack.source_offsets;
        let ids = &pack.source_ids;
        let n = offsets.len();
        if n == 0 || n - 1 != pack.quads.len() {
            return Ok(Check::Offsets);
        }
        let end = ids.len() as u64;
        if offsets[0] != 0 || offsets[n - 1] != end {
            return Ok(Check::Offsets);
        }
        let mut visited = 0usize;
        for row in 0..pack.quads.len() {
            if row.is_multiple_of(VALIDATION_CHECK_ROWS) {
                check()?;
            }
            let lo = offsets[row];
            let hi = offsets[row + 1];
            if lo > hi || hi > end {
                return Ok(Check::Range);
            }
            if lo != hi && !is_asserted(&pack.asserted, row) {
                return Ok(Check::InferredSources);
            }
            let mut previous = None;
            for &id in &ids[lo as usize..hi as usize] {
                if visited.is_multiple_of(VALIDATION_CHECK_ROWS) {
                    check()?;
                }
                if id as usize >= pack.metadata.documents.len() {
                    return Ok(Check::Document);
                }
                if previous.is_some_and(|last| last >= id) {
                    return Ok(Check::Order);
                }
                previous = Some(id);
                visited += 1;
            }
        }
        Ok(Check::Valid)
    }"#);
    fixed(validation, "index", r#"{
        if rows.len() != quads.len() {
            return Ok(IndexCheck::Length);
        }
        let mut previous = None;
        for window in rows.chunks(VALIDATION_CHECK_ROWS) {
            check()?;
            for &row in window {
                let Some(&quad) = quads.get(row as usize) else {
                    return Ok(IndexCheck::RowId);
                };
                let current = key(quad, order);
                if !increasing(previous, current) {
                    return Ok(IndexCheck::Order);
                }
                previous = Some(current);
            }
        }
        Ok(IndexCheck::Valid)
    }"#);
    fixed(validation, "indexes", r#"{
        for (order, rows) in [&pack.spo, &pack.pos, &pack.osp].into_iter().enumerate() {
            match index(&pack.quads, rows, order, check)? {
                IndexCheck::Valid => {}
                error => return Ok(error),
            }
        }
        Ok(IndexCheck::Valid)
    }"#);
    println!("def validationDue (position : Nat) : Bool := decide (position % validationWidth = 0)");
    println!("def releaseValidatedPack (valid live : Bool) : Bool := valid && live");
}
