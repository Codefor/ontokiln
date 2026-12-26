//! Prepared and fresh builds consume the same ordered parser observations.
//! Keep the three cardinality branches, the collection order and the offset
//! in the projection. The check for document ID exhaustion precedes parsing.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let file="crates/compiler/src/v4.rs";
    let b=body(file,"parse_sources");
    let s=Sites::new(&b);
    let block=s.lambda(parse_quote!(sources.iter().enumerate()),"take_while");
    let Expr::Block(check)=block else { panic!("expected source admission block") };
    let check=tail(&check.block);
    emit("document (key : String) (used : List String)",check,&[
        (parse_quote!(source.document_id.is_empty()),"decide (key = \"\")"),
        (parse_quote!(seen.insert(source.document_id.as_str())),"decide (key ∉ used)")]);
    assert_eq!(b,parse_quote!({
        ensure!(offset.checked_add(sources.len()).is_some_and(|count|count<u32::MAX as usize),
            "Pack v4 document ID space exhausted");
        let mut scan = Ok(());
        let source_count = sources.iter().enumerate().take_while(|(index, source)| {
            if CHECKED && index.is_multiple_of(PARSE_CHECK_ROWS) {
                scan = check();
                if scan.is_err() {
                    return false;
                }
            }
            #check
        }).count();
        scan?;
        let parsed=if source_count==0 {
            Vec::new()
        } else if source_count==1 {
            let document = parse_source_with::<CHECKED>(
                &sources[0],
                blank_scope::source_number(offset, 0),
                check
            );
            vec![document]
        } else {
            sources[..source_count].par_iter().enumerate().map(|(document,source)| {
                parse_source_with::<CHECKED>(source,blank_scope::source_number(offset,document),check,)
            }).collect::<Vec<_>>()
        };
        let parsed_sources=parsed.into_iter().collect::<Result<Vec<_>>>()?;
        ensure!(source_count==sources.len(),"duplicate or empty source document ID");
        Ok(parsed_sources)
    }));
    let parsed=syn::parse_file(&std::fs::read_to_string(file).unwrap()).unwrap();
    let size = |name| unique(parsed.items.iter().filter_map(|item| match item {
        syn::Item::Const(c) if c.ident == name => Some(&*c.expr),
        _ => None,
    }), name);
    emit("sourceReadBytes : Nat", size("SNAPSHOT_READ_BYTES"), &[]);
    emit("sourcePullRows : Nat", size("PARSE_CHECK_ROWS"), &[]);
    fixed(file, "read_snapshot", r#"{
        let mut bytes = Vec::new();
        let mut hash = Sha256::new();
        let mut chunk = [0; SNAPSHOT_READ_BYTES];
        loop {
            check()?;
            let count = match file.read(&mut chunk) {
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                other => other?,
            };
            if count == 0 { break; }
            let read = &chunk[..count];
            hash.update(read);
            bytes.extend_from_slice(read);
        }
        Ok((bytes, format!("{:x}", hash.finalize())))
    }"#);
    // The parser pull and admission sites match this identical modulus
    // guard. A stopped read/parse or final check propagates through `?`.
    println!("def sourcePullDue (accepted : Nat) : Bool := decide (accepted % sourcePullRows = 0)");
    println!("def sourcePrepared (ready running : Bool) : Bool := ready && running");
    let number=body("crates/compiler/src/v4/blank_scope.rs","source_number");
    emit("slot (offset index : Nat)",tail(&number),
        &[(parse_quote!(offset),"offset"),(parse_quote!(document),"index")]);
    assert_eq!(body(file,"prepare_sources"),parse_quote!({
        prepare_sources_with::<false>(sources, &|| Ok(()))
    }));
    assert_eq!(body(file,"prepare_sources_checked"),parse_quote!({
        prepare_sources_with::<true>(sources, check)
    }));
    assert_eq!(body(file,"prepare_sources_with"),parse_quote!({
        if CHECKED { check()?; }
        ensure!(!sources.is_empty(),"no RDF sources supplied");
        let parsed_sources = parse_sources::<CHECKED>(sources, 0, BTreeSet::new(), check)?;
        if CHECKED { check()?; }
        Ok(PreparedSources { parsed_sources })
    }),"failed: review {file} stopped preparation");
    assert_eq!(body(file,"PreparedSources::normalize"),parse_quote!({
        self.append_sources::<false>(additional_sources, &|| Ok(()))?;
        compile_parsed(self.parsed_sources)
    }));
    assert_eq!(body(file,"PreparedSources::append_sources"),parse_quote!({
        if additional_sources.is_empty() { return Ok(()); }
        let seen=self.parsed_sources.iter().map(|source| source.document.document_id.as_str()).collect();
        let additional = parse_sources::<CHECKED>(additional_sources, self.parsed_sources.len(), seen, check)?;
        self.parsed_sources.extend(additional);
        Ok(())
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
