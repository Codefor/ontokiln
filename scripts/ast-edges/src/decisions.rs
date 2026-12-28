//! Restricted syntax projection for the Core v4 API. The leaves are observations
//! of input data and library calls. Operators, numeric constants, field choices
//! and branch order come from the Rust syntax. A changed or ambiguous selection
//! must fail extraction. This is not a whole-function translator.
use super::api::read;
use syn::{
    BinOp, Block, Expr, Lit, Macro, Stmt, Token, parse_quote,
    punctuated::Punctuated,
    visit::{self, Visit},
};

mod adapters;
mod analysis;
mod answers;
mod build;
mod build_budget;
mod comparison;
mod cost;
mod governed;
mod hash_join;
mod head_bitmap;
mod head_blocks;
mod index_build;
mod manifest;
mod meter;
mod prefix;
mod program;
mod projection;
mod reads;
mod recent;
mod runtime_budget;
mod saturation_control;
mod shacl_wire;
mod stream;
mod trace;
mod validation;
mod wire;
mod witness;
mod word_order;

// A closed block is one instruction of the restricted interpreter. Never
// match by substring or accept a second, unchecked entry or exit.
fn fixed(path: &str, name: &str, expected: &str) {
    assert_eq!(
        body(path, name),
        syn::parse_str::<Block>(expected).unwrap(),
        "review {path} {name}"
    );
}

fn body(path: &str, name: &str) -> Block {
    let mut items = read(path);
    let mut matches = items
        .remove(name)
        .unwrap_or_else(|| panic!("missing {name} in {path}"));
    assert_eq!(matches.len(), 1, "ambiguous {name}");
    matches.pop().unwrap().1
}

fn unique<T>(mut items: impl Iterator<Item = T>, why: &str) -> T {
    let first = items.next().unwrap_or_else(|| panic!("missing {why}"));
    assert!(items.next().is_none(), "ambiguous {why}");
    first
}

#[derive(Default)]
struct Sites<'a> {
    exprs: Vec<&'a Expr>,
    blocks: Vec<&'a Block>,
    guards: Vec<(String, Expr)>,
}
impl<'a> Visit<'a> for Sites<'a> {
    fn visit_expr(&mut self, expr: &'a Expr) {
        self.exprs.push(expr);
        visit::visit_expr(self, expr);
    }
    fn visit_block(&mut self, block: &'a Block) {
        self.blocks.push(block);
        visit::visit_block(self, block);
    }
    fn visit_macro(&mut self, m: &'a Macro) {
        if m.path.is_ident("ensure") {
            let args = m
                .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
                .unwrap();
            if let Expr::Lit(msg) = &args[1]
                && let Lit::Str(s) = &msg.lit
            {
                self.guards.push((s.value(), args[0].clone()));
            }
        }
    }
}
impl<'a> Sites<'a> {
    fn new(b: &'a Block) -> Self {
        let mut sites = Self::default();
        sites.visit_block(b);
        sites
    }
    fn ensure(&self, message: &str) -> &Expr {
        &unique(
            self.guards.iter().filter(|(name, _)| name == message),
            message,
        )
        .1
    }
    fn condition(&self, target: Block) -> &Expr {
        unique(
            self.exprs.iter().filter_map(|e| match e {
                Expr::If(x) if x.then_branch == target && x.else_branch.is_none() => Some(&*x.cond),
                _ => None,
            }),
            "conditional branch",
        )
    }
    fn lambda(&self, receiver: Expr, method: &str) -> &Expr {
        unique(
            self.exprs.iter().filter_map(|e| {
                if let Expr::MethodCall(c) = e
                    && *c.receiver == receiver
                    && c.method == method
                    && c.args.len() == 1
                    && let Expr::Closure(f) = &c.args[0]
                {
                    return Some(&*f.body);
                }
                None
            }),
            method,
        )
    }
    fn local(&self, name: &str) -> &Expr {
        unique(
            self.blocks.iter().flat_map(|b| &b.stmts).filter_map(|s| {
                if let Stmt::Local(l) = s
                    && let syn::Pat::Ident(p) = &l.pat
                    && p.ident == name
                {
                    return Some(&*l.init.as_ref().unwrap().expr);
                }
                None
            }),
            name,
        )
    }
    fn sequence(&self, block: Block) {
        unique(
            self.blocks
                .iter()
                .flat_map(|b| b.stmts.windows(block.stmts.len()))
                .filter(|w| *w == block.stmts),
            "required statement sequence",
        );
    }
}

// Only closed substitutions are admitted. Never interpolate source text as Lean.
fn term(e: &Expr, inputs: &[(Expr, &str)]) -> String {
    if let Some((_, name)) = inputs.iter().find(|(x, _)| x == e) {
        return format!("({name})");
    }
    match e {
        Expr::Paren(p) => term(&p.expr, inputs),
        Expr::Block(b) if b.block.stmts.len() == 1 => term(tail(&b.block), inputs),
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => {
            format!("(!{})", term(&u.expr, inputs))
        }
        Expr::Lit(l) => match &l.lit {
            Lit::Int(n) => n.base10_parse::<u64>().unwrap().to_string(),
            Lit::Byte(b) => b.value().to_string(),
            Lit::Bool(b) => b.value.to_string(),
            Lit::Str(s) => quoted(&s.value()),
            _ => panic!("unsupported literal"),
        },
        Expr::Binary(b) => {
            let x = term(&b.left, inputs);
            let y = term(&b.right, inputs);
            let op = match b.op {
                BinOp::And(_) => "&&",
                BinOp::Or(_) => "||",
                BinOp::Eq(_) => "=",
                BinOp::Ne(_) => "≠",
                BinOp::Lt(_) => "<",
                BinOp::Gt(_) => ">",
                BinOp::Le(_) => "≤",
                BinOp::Ge(_) => "≥",
                BinOp::Add(_) => "+",
                BinOp::Sub(_) => "-",
                BinOp::Mul(_) => "*",
                BinOp::Div(_) => "/",
                BinOp::Rem(_) => "%",
                _ => panic!("unsupported binary operation"),
            };
            if matches!(op, "&&" | "||" | "+" | "-" | "*" | "/" | "%") {
                format!("({x} {op} {y})")
            } else {
                format!("(decide ({x} {op} {y}))")
            }
        }
        _ => panic!("unsupported expression: {e:?}"),
    }
}

fn quoted(s: &str) -> String {
    assert!(
        s.bytes()
            .all(|c| c.is_ascii_graphic() && c != b'"' && c != b'\\')
    );
    format!("\"{s}\"")
}

fn tail(b: &Block) -> &Expr {
    let Some(Stmt::Expr(e, None)) = b.stmts.last() else {
        panic!("missing tail expression")
    };
    e
}
fn emit(signature: &str, expr: &Expr, fields: &[(Expr, &str)]) {
    println!("def {signature} := {}", term(expr, fields));
}

pub fn extract() {
    // Field parameters stay positional when a mutation drops a reference.
    println!(
        "import Std\nimport crates.pack.src.v4.StreamWire\nnamespace Captured\nset_option linter.unusedVariables false"
    );
    build::extract();
    manifest::extract();
    prefix::extract();
    reads::extract();
    trace::extract();
    analysis::extract();
    adapters::extract();
    shacl_wire::extract();
    witness::extract();
    answers::extract();
    meter::extract();
    runtime_budget::extract();
    program::extract();
    projection::extract();
    wire::extract();
    comparison::extract();
    cost::extract();
    governed::extract();
    head_bitmap::extract();
    head_blocks::extract();
    index_build::extract();
    recent::extract();
    stream::extract();
    build_budget::extract();
    word_order::extract();
    saturation_control::extract();
    validation::extract();
    println!("end Captured");
}
