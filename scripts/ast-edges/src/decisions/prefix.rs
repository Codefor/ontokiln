//! Prepared and fresh builds consume the same ordered parser observations.
//! Keep the three cardinality branches, the collection order and the offset
//! in the projection. The check for document ID exhaustion precedes parsing.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let file="crates/compiler/src/v4.rs";
    let b=body(file,"parse_sources");
    let s=Sites::new(&b);
    let check=s.lambda(parse_quote!(sources.iter()),"take_while");
    emit("document (key : String) (used : List String)",check,&[
        (parse_quote!(source.document_id.is_empty()),"decide (key = \"\")"),
        (parse_quote!(seen.insert(source.document_id.as_str())),"decide (key ∉ used)")]);
    assert_eq!(b,parse_quote!({
        ensure!(offset.checked_add(sources.len()).is_some_and(|count|count<u32::MAX as usize),
            "Pack v4 document ID space exhausted");
        let source_count=sources.iter().take_while(|source| #check).count();
        let parsed=if source_count==0 {
            Vec::new()
        } else if source_count==1 {
            vec![parse_source(
                &sources[0],
                blank_scope::source_number(offset, 0),
            )]
        } else {
            sources[..source_count].par_iter().enumerate().map(|(document,source)| {
                parse_source(source,blank_scope::source_number(offset,document))
            }).collect::<Vec<_>>()
        };
        let parsed_sources=parsed.into_iter().collect::<Result<Vec<_>>>()?;
        ensure!(source_count==sources.len(),"duplicate or empty source document ID");
        Ok(parsed_sources)
    }));
    let number=body("crates/compiler/src/v4/blank_scope.rs","source_number");
    emit("slot (offset index : Nat)",tail(&number),
        &[(parse_quote!(offset),"offset"),(parse_quote!(document),"index")]);
    assert_eq!(body(file,"prepare_sources"),parse_quote!({
        ensure!(!sources.is_empty(),"no RDF sources supplied");
        Ok(PreparedSources {parsed_sources:parse_sources(sources,0,BTreeSet::new())?,})
    }));
    assert_eq!(body(file,"PreparedSources::normalize"),parse_quote!({
        let seen=self.parsed_sources.iter().map(|source| source.document.document_id.as_str()).collect();
        let additional=parse_sources(additional_sources,self.parsed_sources.len(),seen)?;
        self.parsed_sources.extend(additional);
        compile_parsed(self.parsed_sources)
    }));
    assert_eq!(body("src/engine.rs","OntologyEngine::build"),parse_quote!({
        publication::built(prepare_sources(sources).and_then(|p|p.build(&[],profile,rules)))
    }));
    assert_eq!(body("src/engine.rs","OntologyEngine::build_prepared"),parse_quote!({
        publication::built(prepared.build(additional_sources,profile,rules))
    }));
    let parsed=body(file,"parse_snapshot");
    assert_eq!(*tail(&parsed),parse_quote!(Ok(ParsedSource {
        document: Document {
            document_id:source.document_id.clone(),
            sha256:source.expected_sha256.clone(),
            format:source.format.clone(),
            base_iri:base,
        },
        terms,
        quads,
    })));
}
