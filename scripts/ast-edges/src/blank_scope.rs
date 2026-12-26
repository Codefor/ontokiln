//! Project the two RDF object call sites and the single-child cursor loop.
//! Only the recognized syntax is interpreted. A bypass is a disabled action
//! in Lean. Unknown syntax fails extraction and cannot count as a mutant kill.
use std::fs;
use syn::{Block, Expr, ImplItem, Item, Stmt, parse_quote};

fn function<'a>(file: &'a syn::File, name: &str) -> &'a Block {
    let mut found = file.items.iter().filter_map(|item| match item {
        Item::Fn(f) if f.sig.ident == name => Some(f.block.as_ref()),
        _ => None,
    });
    let body = found.next().expect("missing compiler function");
    assert!(found.next().is_none());
    body
}

fn sink<'a>(stmt: &'a Stmt, receiver: Expr, method: &str, arity: usize) -> &'a Expr {
    let Stmt::Expr(Expr::MethodCall(call), Some(_)) = stmt else {
        panic!("expected an unconditional sink")
    };
    assert_eq!(*call.receiver, receiver);
    assert_eq!(call.method, method);
    assert_eq!(call.args.len(), 1);
    let Expr::Array(row) = &call.args[0] else {
        panic!("expected a row")
    };
    assert_eq!(row.elems.len(), arity);
    &row.elems[arity - 1]
}

fn compiler_call(body: &Block) -> bool {
    let [.., parser, Stmt::Expr(Expr::Loop(rows), _), _] = body.stmts.as_slice() else {
        panic!("expected the compiler's quad loop")
    };
    assert_eq!(
        *parser,
        parse_quote!(let mut parser = parser.for_slice(bytes);)
    );
    let [
        stop,
        pull,
        Stmt::Local(_),
        Stmt::Local(_),
        Stmt::Local(_),
        Stmt::Local(_),
        object,
        push,
    ] = rows.body.stmts.as_slice()
    else {
        panic!("unexpected compiler row assembly")
    };
    assert_eq!(
        *stop,
        parse_quote! {
            if CHECKED && quads.len().is_multiple_of(PARSE_CHECK_ROWS) {
                check()?;
            }
        }
    );
    assert_eq!(
        *pull,
        parse_quote!(let Some(quad) = parser.next() else { break; };)
    );
    let last = sink(push, parse_quote!(quads), "push", 4);
    assert_eq!(*last, parse_quote!(intern(&mut terms, object)?));
    if *object == parse_quote!(let object = quad.object;) {
        return false;
    }
    assert_eq!(
        *object,
        parse_quote!(let object = scope_object(quad.object, &mut scope);)
    );
    true
}

fn shapes_call(file: &syn::File) -> bool {
    let mut bodies = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Impl(i) if i.trait_.is_none() && *i.self_ty == parse_quote!(OntologyEngine) => {
                Some(i.items.iter())
            }
            _ => None,
        })
        .flatten()
        .filter_map(|member| match member {
            ImplItem::Fn(f) if f.sig.ident == "validate_shape_sources" => Some(&f.block),
            _ => None,
        });
    let body = bodies.next().expect("missing external shapes loader");
    assert!(bodies.next().is_none());
    assert_eq!(
        *body,
        parse_quote!({
            let shapes = read_shape_sources(sources, |_, _| {})?;
            self.validate(Some(&shapes), selected_shapes, focus_node, max_depth)
        })
    );
    let loader = function(file, "read_shape_sources");
    let [init, Stmt::Expr(Expr::ForLoop(docs), _), result] = loader.stmts.as_slice() else {
        panic!("expected the Shapes document loop")
    };
    assert_eq!(*init, parse_quote!(let mut shapes = Graph::default();));
    assert_eq!(*result, Stmt::Expr(parse_quote!(Ok(shapes)), None));
    assert_eq!(*docs.expr, parse_quote!(sources.iter().enumerate()));
    let [.., Stmt::Expr(Expr::ForLoop(rows), _)] = docs.body.stmts.as_slice() else {
        panic!("expected the Shapes quad loop")
    };
    assert_eq!(
        *rows.expr,
        parse_quote!(parser.for_reader(bytes.as_slice()))
    );
    let [Stmt::Local(_), subject, observe, insert] = rows.body.stmts.as_slice() else {
        panic!("unexpected Shapes row assembly")
    };
    assert_eq!(
        *subject,
        parse_quote! {
            let subject = match quad.subject {
                oxrdf::NamedOrBlankNode::BlankNode(blank) => scope(blank).to_string(),
                term => term.to_string(),
            };
        }
    );
    assert_eq!(*observe, parse_quote!(observe(document, &subject);));
    let object = sink(insert, parse_quote!(shapes.triples), "insert", 3);
    if *object == parse_quote!(quad.object.to_string()) {
        return false;
    }
    assert_eq!(
        *object,
        parse_quote!(ontokiln_compiler::v4::scope_object(quad.object, &mut scope).to_string())
    );
    true
}

fn action(stmts: &[Stmt], expected: Stmt) -> bool {
    match stmts {
        [] => false,
        [actual] if *actual == expected => true,
        _ => panic!("unexpected blank-node action"),
    }
}

fn cursor(body: &Block) -> (bool, bool) {
    let [
        start,
        Stmt::Expr(Expr::While(w), None),
        terminal @ ..,
        result,
    ] = body.stmts.as_slice()
    else {
        panic!("expected the object cursor loop")
    };
    assert_eq!(*start, parse_quote!(let mut cursor = &mut object;));
    assert_eq!(*result, Stmt::Expr(parse_quote!(object), None));
    assert_eq!(*w.cond, parse_quote!(let Term::Triple(triple) = cursor));
    let (advance, subject) = w.body.stmts.split_last().expect("missing cursor advance");
    assert_eq!(*advance, parse_quote!(cursor = &mut triple.object;));
    let visit_subject = action(
        subject,
        parse_quote!(
            if let NamedOrBlankNode::BlankNode(blank) = &mut triple.subject {
                *blank = scope(blank.clone());
            }
        ),
    );
    let visit_leaf = action(
        terminal,
        parse_quote!(if let Term::BlankNode(blank) = cursor {
            *blank = scope(blank.clone());
        }),
    );
    (visit_subject, visit_leaf)
}

pub(super) fn extract() {
    let read = |path| syn::parse_file(&fs::read_to_string(path).unwrap()).unwrap();
    let compiler = read("crates/compiler/src/v4.rs");
    let input = compiler_call(function(&compiler, "parse_snapshot"));
    let shapes = shapes_call(&read("src/engine.rs"));
    let (subject, leaf) = cursor(function(&compiler, "scope_object"));
    println!("import crates.compiler.src.v4.blank_scope.Walk\nnamespace BlankWalk");
    println!("def extracted : Plan := ⟨{input}, {shapes}, {subject}, {leaf}⟩\nend BlankWalk");
}
