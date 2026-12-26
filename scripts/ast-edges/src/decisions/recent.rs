//! Keep both slots local to one parse and pin all four dictionary calls.
//! Project the width test and length/content guard. Slice equality itself
//! and the representation of a NamedNode remain library assumptions.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let file = "crates/compiler/src/v4/recent.rs";
    let parsed = syn::parse_file(&std::fs::read_to_string(file).unwrap()).unwrap();
    let slot = unique(parsed.items.iter().filter_map(|item| match item {
        syn::Item::Struct(s) if s.ident == "Recent" => Some(s),
        _ => None,
    }), "Recent storage");
    assert_eq!(*slot, parse_quote!(pub(super) struct Recent {
        bytes: [u8; 128], used: u8, id: u32,
    }), "review {file} storage");
    let src = read(file);
    let verify = |name: &str, expected: syn::ItemFn| {
        assert!(
            matches!(src.get(name).map(Vec::as_slice), Some([(sig, block)])
                if sig == &expected.sig && *block == *expected.block),
            "failed: review {file} {name}"
        );
    };
    let b = body(file, "eligible");
    let guard = tail(&b);
    verify("eligible", parse_quote!(fn eligible(width: usize) -> bool { #guard }));
    emit("iriEligible (width : Nat) : Bool", guard, &[(parse_quote!(width), "width")]);
    let b = body(file, "Recent::matches");
    let hit = tail(&b);
    verify("Recent::matches", parse_quote!(fn matches(&self, key: &[u8]) -> bool { #hit }));
    emit("iriHit (used width : Nat) (same : Bool) : Bool", hit, &[
        (parse_quote!(usize::from(self.used)), "used"),
        (parse_quote!(key.len()), "width"),
        (parse_quote!(&self.bytes[..key.len()] == key), "same"),
    ]);
    verify("Recent::new", parse_quote! {
        pub(super) fn new() -> Self {
            Self { bytes: [0; 128], used: 0, id: 0, }
        }
    });
    verify("Recent::resolve", parse_quote! {
        pub(super) fn resolve(&mut self, terms: &mut LocalTerms, term: Term) -> Result<u32> {
            let Term::NamedNode(name) = &term else { return intern(terms, term); };
            let key = name.as_str().as_bytes();
            let width = key.len();
            if !eligible(width) { return intern(terms, term); }
            if self.matches(key) { return Ok(self.id); }
            self.used = 0;
            self.bytes[..width].copy_from_slice(key);
            self.id = intern(terms, term)?;
            self.used = width as u8;
            Ok(self.id)
        }
    });
    let file = "crates/compiler/src/v4.rs";
    let parsed = syn::parse_file(&std::fs::read_to_string(file).unwrap()).unwrap();
    let terms = unique(parsed.items.iter().filter_map(|item| match item {
        syn::Item::Struct(s) if s.ident == "LocalTerms" => Some(s),
        _ => None,
    }), "LocalTerms storage");
    assert_eq!(*terms, parse_quote!(
        #[derive(Default)]
        struct LocalTerms {
            named: IndexMap<NamedNode, u32>,
            other: HashMap<Term, u32>,
        }
    ), "review {file} local term storage");
    fixed(file, "intern", r#"{
        source_ids::intern(terms, term).context("Pack v4 term ID space exhausted")
    }"#);
    fixed(file, "LocalTerms::get", r#"{
        match text {
            Term::NamedNode(name) => self.named.get(name).copied(),
            other => self.other.get(other).copied(),
        }
    }"#);
    fixed(file, "LocalTerms::get_or_insert", r#"{
        match text {
            Term::NamedNode(name) => *self.named.entry(name).or_insert(id),
            other => *self.other.entry(other).or_insert(id),
        }
    }"#);
    fixed(file, "LocalTerms::into_terms", r#"{
        self.named
            .into_iter()
            .map(|(name, id)| (Term::NamedNode(name), id))
            .chain(self.other)
    }"#);
    fixed(file, "LocalTerms::iter", r#"{
        self.named
            .iter()
            .map(|(name, id)| (LocalTermRef::Named(name), *id))
            .chain(self.other.iter().map(|(term, id)| (LocalTermRef::Other(term), *id)),)
    }"#);
    fixed(file, "LocalTermRef::as_term", r#"{
        match self {
            Self::Named(name) => name.as_ref().into(),
            Self::Other(term) => term.as_ref(),
        }
    }"#);
    let count = body(file, "LocalTerms::len");
    emit("localTermCount (named other : Nat) : Nat", tail(&count), &[
        (parse_quote!(self.named.len()), "named"),
        (parse_quote!(self.other.len()), "other"),
    ]);
    println!("def localTermLookup (named : Bool) (iri other : Option Nat) : Option Nat :=");
    println!("  if named then iri else other");
    let b = body(file, "parse_snapshot");
    let [terms, quads, _, _, _, _, subjects, predicates, parser, rows, _] = b.stmts.as_slice() else {
        panic!("failed: review {file} parse_snapshot")
    };
    assert_eq!([terms, quads, subjects, predicates, parser, rows].map(Clone::clone), [
        parse_quote!(let mut terms = LocalTerms::default();),
        parse_quote!(let mut quads = Vec::new();),
        parse_quote!(let mut subjects = recent::Recent::new();),
        parse_quote!(let mut predicates = recent::Recent::new();),
        parse_quote!(let mut parser = parser.for_slice(bytes);),
        parse_quote! {
            loop {
                if CHECKED && quads.len().is_multiple_of(PARSE_CHECK_ROWS) {
                    check()?;
                }
                let Some(quad) = parser.next() else { break; };
                let quad = quad.map_err(oxrdfio::RdfParseError::Syntax)
                    .with_context(|| format!("parse RDF document {}", source.document_id))?;
                let graph = match quad.graph_name {
                    GraphName::DefaultGraph => None,
                    GraphName::NamedNode(name) => Some(Term::NamedNode(name)),
                    GraphName::BlankNode(blank) => Some(Term::BlankNode(scope(blank))),
                };
                let subject = match quad.subject {
                    NamedOrBlankNode::NamedNode(name) => Term::NamedNode(name),
                    NamedOrBlankNode::BlankNode(blank) => Term::BlankNode(scope(blank)),
                };
                let predicate = Term::NamedNode(quad.predicate);
                let object = scope_object(quad.object, &mut scope);
                quads.push([
                    graph.map(|value| intern(&mut terms, value)).transpose()?.unwrap_or(DEFAULT_GRAPH),
                    subjects.resolve(&mut terms, subject)?,
                    predicates.resolve(&mut terms, predicate)?,
                    intern(&mut terms, object)?,
                ]);
            }
        },
    ], "review {file} parse_snapshot");
}
