//! Closed syntax projection of the production Spargebra visitor. Rustc
//! checks the types. Only fallible recursive calls, for-all loops, if-let
//! and exhaustive matches are accepted. Never skip unknown statements.
use std::{collections::BTreeMap, fs};
use syn::{Expr, ImplItem, Item, Lit, Member, Pat, Stmt};

mod api;
mod blank_scope;
mod decisions;
mod rebuild;

type Env = BTreeMap<String, String>;
type Edges = Vec<(String, String)>;

fn name(e: &Expr) -> String {
    let Expr::Path(p) = e else {
        panic!("expected a binding")
    };
    p.path.get_ident().unwrap().to_string()
}

fn field(m: &Member) -> String {
    let Member::Named(n) = m else {
        panic!("expected a named field")
    };
    n.to_string()
}

fn place(e: &Expr, env: &Env) -> String {
    match e {
        Expr::Reference(r) if r.mutability.is_some() => place(&r.expr, env),
        Expr::Field(f) if place(&f.base, env) == "self" => field(&f.member),
        Expr::Field(f) => format!("{}.{}", place(&f.base, env), field(&f.member)),
        Expr::MethodCall(m) if m.method == "dataset_mut" && m.args.is_empty() => {
            assert_eq!(place(&m.receiver, env), "self");
            "dataset".into()
        }
        _ => env[&name(e)].clone(),
    }
}

fn bind(p: &Pat, prefix: &str, env: &mut Env) {
    match p {
        Pat::Ident(v) if v.subpat.is_none() => {
            env.insert(v.ident.to_string(), prefix.into());
        }
        Pat::Wild(_) => (),
        Pat::Tuple(t) => {
            for (i, v) in t.elems.iter().enumerate() {
                bind(v, &format!("{prefix}.{i}"), env);
            }
        }
        Pat::Or(arms) => {
            let mut same = None;
            for pat in &arms.cases {
                let Pat::TupleStruct(t) = pat else {
                    panic!("order pattern")
                };
                assert!(matches!(
                    t.path.segments.last().unwrap().ident.to_string().as_str(),
                    "Asc" | "Desc"
                ));
                let mut branch = env.clone();
                constructor(pat, prefix, &mut branch);
                if let Some(prev) = &same {
                    assert_eq!(prev, &branch);
                }
                same = Some(branch);
            }
            *env = same.unwrap();
        }
        _ => panic!("unsupported field binding"),
    }
}

fn constructor(p: &Pat, base: &str, env: &mut Env) -> String {
    let (path, fields): (_, Vec<_>) = match p {
        Pat::TupleStruct(t) => (
            &t.path,
            t.elems
                .iter()
                .enumerate()
                .map(|(i, p)| (i.to_string(), p))
                .collect(),
        ),
        Pat::Struct(t) => (
            &t.path,
            t.fields
                .iter()
                .map(|f| (field(&f.member), &*f.pat))
                .collect(),
        ),
        _ => panic!("expected a constructor"),
    };
    let tag = path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join(".");
    let prefix = if base.ends_with('?') {
        format!("{base}{}.", path.segments.last().unwrap().ident)
    } else if base.is_empty() {
        String::new()
    } else {
        format!("{base}.")
    };
    for (label, pat) in fields {
        bind(pat, &format!("{prefix}{label}"), env);
    }
    tag
}

fn sequence(stmts: &[Stmt], env: &Env, edges: &mut Edges) {
    for stmt in stmts {
        let Stmt::Expr(e, _) = stmt else {
            panic!("unexpected statement")
        };
        lower(e, env, edges);
    }
}

fn lower(e: &Expr, env: &Env, edges: &mut Edges) {
    match e {
        Expr::Block(b) if b.label.is_none() => sequence(&b.block.stmts, env, edges),
        Expr::ForLoop(f) if f.label.is_none() => {
            let mut local = env.clone();
            let elements = if let Expr::MethodCall(m) = &*f.expr {
                assert!(m.method == "flatten" && m.args.is_empty());
                let Expr::MethodCall(it) = &*m.receiver else {
                    panic!("expected iter_mut")
                };
                assert!(it.method == "iter_mut" && it.args.is_empty());
                format!("{}[]?Some.0", place(&it.receiver, env))
            } else {
                format!("{}[]", place(&f.expr, env))
            };
            bind(&f.pat, &elements, &mut local);
            sequence(&f.body.stmts, &local, edges);
        }
        Expr::If(i) if i.else_branch.is_none() => {
            let Expr::Let(l) = &*i.cond else {
                panic!("expected if let")
            };
            let mut local = env.clone();
            constructor(&l.pat, &format!("{}?", place(&l.expr, env)), &mut local);
            sequence(&i.then_branch.stmts, &local, edges);
        }
        Expr::Try(t) => {
            let Expr::MethodCall(m) = &*t.expr else {
                panic!("expected visitor call")
            };
            assert_eq!(name(&m.receiver), "self");
            let mut op = m.method.to_string();
            let mut source = place(&m.args[0], env);
            match op.as_str() {
                "term" => {
                    assert_eq!(m.args.len(), 2);
                    let Expr::Lit(expr) = &m.args[1] else {
                        panic!("nonconstant role")
                    };
                    let Lit::Bool(role) = &expr.lit else {
                        panic!("expected bool")
                    };
                    if role.value {
                        op = "subject".into();
                    }
                }
                "rows" => {
                    assert_eq!(m.args.len(), 2);
                    source = format!("{source},{}", place(&m.args[1], env));
                }
                "cell" | "query" | "pattern" | "path" | "expr" | "iri" | "triple"
                | "substitute" => {
                    assert_eq!(m.args.len(), 1)
                }
                _ => panic!("unknown action {op}"),
            }
            edges.push((source, op));
        }
        _ => panic!("unexpected visitor control flow"),
    }
}

// Follow the two calls into the visitor as well as the recursive edges.
// Table validation, Slots construction and the consumption check are
// outside this projection. Require an unconditional call on the returned value.
fn entry(stmts: &[Stmt], receiver: &str, value: &str) -> Edges {
    let (tail, body) = stmts.split_last().unwrap();
    let Stmt::Expr(Expr::Call(ok), None) = tail else {
        panic!("expected a returned value")
    };
    assert!(name(&ok.func) == "Ok" && ok.args.len() == 1 && name(&ok.args[0]) == value);
    let mut edges = vec![];
    for stmt in body {
        let Stmt::Expr(Expr::Try(t), Some(_)) = stmt else {
            panic!("expected an unconditional visitor call")
        };
        let Expr::MethodCall(call) = &*t.expr else {
            panic!("expected a visitor method")
        };
        assert!(name(&call.receiver) == receiver && call.args.len() == 1);
        let Expr::Reference(arg) = &call.args[0] else {
            panic!("expected a mutable reference")
        };
        assert!(arg.mutability.is_some());
        edges.push((name(&arg.expr), call.method.to_string()));
    }
    edges
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("decisions") {
        decisions::extract();
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("rebuild") {
        rebuild::extract();
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("api") {
        api::extract();
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("blank-scope") {
        blank_scope::extract();
        return;
    }
    let input = fs::read_to_string("crates/reasoner/src/parameters.rs").unwrap();
    let file = syn::parse_file(&input).unwrap();
    let mut methods = BTreeMap::new();
    let mut bind_tables = None;
    let mut template = None;
    for item in &file.items {
        if let Item::Fn(f) = item
            && f.sig.ident == "bind_tables"
        {
            assert!(bind_tables.replace(f).is_none());
        }
        let Item::Impl(imp) = item else { continue };
        let syn::Type::Path(ty) = &*imp.self_ty else {
            continue;
        };
        if ty.path.segments.last().unwrap().ident != "Slots" {
            continue;
        }
        for member in &imp.items {
            if let ImplItem::Fn(f) = member {
                if let Some((_, path, _)) = &imp.trait_ {
                    if path.segments.last().unwrap().ident == "Values" && f.sig.ident == "template"
                    {
                        assert!(template.replace(f).is_none());
                    }
                } else {
                    assert!(methods.insert(f.sig.ident.to_string(), f).is_none());
                }
            }
        }
    }
    let [
        Stmt::Local(_),
        Stmt::Expr(Expr::ForLoop(_), _),
        Stmt::Local(init),
        rest @ ..,
        Stmt::Macro(check),
        tail,
    ] = bind_tables.unwrap().block.stmts.as_slice()
    else {
        panic!("unexpected bind_tables control flow")
    };
    assert!(matches!(&init.pat, Pat::Ident(v) if v.ident == "slots"));
    assert!(check.mac.path.is_ident("ensure"));
    let mut calls = rest.to_vec();
    calls.push(tail.clone());
    let mut rows = vec![
        ("bind_tables".to_owned(), entry(&calls, "slots", "query")),
        (
            "template".to_owned(),
            entry(&template.unwrap().block.stmts, "self", "slot"),
        ),
    ];
    for op in [
        "walk", "cells", "query", "triple", "path", "expr", "pattern",
    ] {
        let f = methods[op];
        let syn::FnArg::Typed(arg) = &f.sig.inputs[1] else {
            panic!("missing argument")
        };
        let mut env = Env::new();
        bind(&arg.pat, "self", &mut env);
        let (tail, body) = f.block.stmts.split_last().unwrap();
        let Stmt::Expr(Expr::Call(ok), None) = tail else {
            panic!("expected Ok(())")
        };
        assert!(
            name(&ok.func) == "Ok"
                && ok.args.len() == 1
                && matches!(&ok.args[0],Expr::Tuple(t) if t.elems.is_empty())
        );
        if matches!(op, "walk" | "cells" | "triple") {
            let mut edges = vec![];
            sequence(body, &env, &mut edges);
            rows.push((
                match op {
                    "walk" => "Root",
                    "cells" => "Cells",
                    _ => "Triple",
                }
                .to_string(),
                edges,
            ));
            continue;
        }
        let [Stmt::Expr(Expr::Match(m), _)] = body else {
            panic!("expected a single match")
        };
        assert_eq!(place(&m.expr, &env), "self");
        for arm in &m.arms {
            assert!(arm.guard.is_none());
            let pats = match &arm.pat {
                Pat::Or(o) => o.cases.iter().collect(),
                p => vec![p],
            };
            for pat in pats {
                let mut local = env.clone();
                let tag = constructor(pat, "", &mut local);
                let mut edges = vec![];
                lower(&arm.body, &local, &mut edges);
                rows.push((tag, edges));
            }
        }
    }
    println!("import crates.reasoner.src.parameters.traversal\nnamespace ParameterWalk");
    println!("def extracted : Layout := {rows:?}\nend ParameterWalk");
}
