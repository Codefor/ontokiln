//! AP10. Resolve the selected RDF terms before consulting the physical
//! index. Missing IDs must not be passed as wildcard arguments.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let file="src/engine/provenance.rs";
    let b=body(file,"matches");
    let sites=Sites::new(&b);
    let lookup=unique(sites.exprs.iter().filter_map(|e|match e {
        Expr::ForLoop(f)=>Some(&*f.expr),_=>None
    }),"lookup");
    filters(lookup);
    assert_eq!(b,parse_quote!({
        let Some(object)=object else { return json!({"status":"no_value", "quads":[]}); };
        let Some(predicate)=predicate.filter(|p|p.starts_with('<')) else {
            return json!({"status":"no_direct_path", "quads":[]});
        };
        let mut quads=Vec::new();
        if let (Some(s),Some(p),Some(o))=(
            subject.and_then(|term|pack.term_id(term)),pack.term_id(predicate),pack.term_id(object),
        ) {
            for (index,[graph,_,_,_]) in #lookup {
                let graph_term=(graph!=DEFAULT_GRAPH).then(||pack.term(graph).expect("validated graph"));
                let documents=pack.sources(index).expect("validated row").iter()
                    .map(|&n|reference(pack,n as usize,catalog)).collect::<Vec<_>>();
                quads.push(json!({"graph_term":graph_term,"asserted":pack.is_asserted(index),"documents":documents,}));
            }
        }
        json!({"status":if quads.is_empty(){"no_match"}else{"matched"},"quads":quads})
    }));
    let b=body(file,"validate");
    let sites=Sites::new(&b);
    let subj=sites.local("subject");
    let obj=sites.local("object");
    let other=sites.local("other");
    assert_eq!(b,parse_quote!({
        let mut definitions=Definitions::new();
        let shapes=sources.map(|docs| {
            read_shape_sources(docs,|index,subject| {
                definitions.entry(subject.to_owned()).or_default().insert(index);
            })
        }).transpose()?;
        let mut outcome=engine.validate(shapes.as_ref(),selected_shapes,focus_node,max_depth)?;
        let pack=engine.pack();
        let mut catalog=BTreeMap::new();
        let rows=outcome["report"]["violations"].as_array_mut().context("missing SHACL violations")?;
        for row in rows {
            let mut definitions_for=|name:&str| {
                definition_documents(pack,sources,&mut definitions,&mut catalog,row[name].as_str(),)
            };
            let shape=definitions_for("source_shape");
            let constraint=definitions_for("source_constraint");
            let subject=#subj;
            let object=#obj;
            let mut evidence=json!({
                "shape_documents":shape, "constraint_documents":constraint,
                "data":matches(pack,subject,row["path"].as_str(),object,&mut catalog),
            });
            if let Some(property)=row["compared_property"].as_str() {
                let other=#other;
                evidence["comparison"]=matches(pack,subject,Some(property),other,&mut catalog);
            }
            row["provenance"]=evidence;
        }
        outcome["report"]["provenance"]=json!({
            "documents":catalog,
            "source_tree_digest":pack.metadata().source_tree_digest,
            "semantic_fingerprint":pack.metadata().semantic_fingerprint,
            "embedded_shapes":sources.is_none(),
        });
        Ok(outcome)
    }));
    println!("def annotate {{α β : Type}} (evidence : α → β) (rows : List α) :=
  rows.map (fun r => (r, evidence r))");
    emit("subject {α : Type} (explicit focus : Option α)",subj,&[
        (parse_quote!(row["subject_term"].as_str().or_else(||row["focus_term"].as_str())),"explicit.orElse (fun _ => focus)"),
        (parse_quote!(row["focus_term"].as_str()),"focus")]);
    emit("object {α : Type} (value : Option α)",obj,&[(parse_quote!(row["value_term"].as_str()),"value")]);
    emit("compared {α : Type} (value alternative : Option α)",other,&[
        (parse_quote!(row["compared_term"].as_str().or(object)),"alternative.orElse (fun _ => value)"),
        (parse_quote!(object),"value")]);
    let defs=body(file,"definition_documents");
    let sites=Sites::new(&defs);
    let origin=sites.local("key");
    let refer=body(file,"reference");
    let keys=Sites::new(&refer);
    let label=keys.local("key");
    assert_eq!(refer,parse_quote!({
        let key=#label;
        catalog.entry(key.clone()).or_insert_with(||pack.metadata().documents[index].clone());
        key
    }));
    assert_eq!(defs,parse_quote!({
        let Some(name)=name else {return Vec::new()};
        let term=if name.starts_with("_:"){name.to_owned()}else{iri(name)};
        let indices=definitions.entry(term.clone()).or_insert_with(|| {
            let mut found=BTreeSet::new();
            if sources.is_none() && let Some(id)=pack.term_id(&term) {
                for (index,_) in pack.matching(Some(id),None,None,None,View::Asserted) {
                    found.extend(pack.sources(index).expect("validated row").iter().map(|&n|n as usize),);
                }
            }
            found
        });
        indices.iter().map(|&index|match sources {
            Some(docs)=>{
                let key=#origin;
                catalog.entry(key.clone()).or_insert_with(|| {
                    let source=&docs[index];
                    Document {
                        document_id:source.document_id.clone(),sha256:source.expected_sha256.clone(),
                        format:source.format.clone(),base_iri:source.base_iri.clone(),
                    }
                });
                key
            }
            None=>reference(pack,index,catalog),
        }).collect()
    }));
    for (name,expr) in [("shapeTag",origin),("packTag",label)] {
        let Expr::Macro(m)=expr else {panic!()};
        assert!(m.mac.path.is_ident("format"));
        let fmt=m.mac.parse_body::<syn::LitStr>().unwrap().value();
        let tag=fmt.strip_suffix("{index}").unwrap();
        assert!(!tag.contains(['{','}']));
        println!("def {name} : String := {}",quoted(tag));
    }
    let source=body("src/engine.rs","read_shape_sources");
    let s=Sites::new(&source);
    s.sequence(parse_quote!({
        let subject=match quad.subject {
            oxrdf::NamedOrBlankNode::BlankNode(blank)=>scope(blank).to_string(),
            term=>term.to_string(),
        };
        observe(document,&subject);
        shapes.triples.insert([
            subject,quad.predicate.to_string(),
            ontokiln_compiler::v4::scope_object(quad.object,&mut scope).to_string(),
        ]);
    }));
    assert_eq!(body("src/rdf_graph.rs","iri"),parse_quote!({format!("<{s}>")}));
}

fn filters(call: &Expr) {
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
}
