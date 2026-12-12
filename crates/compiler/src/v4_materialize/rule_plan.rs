//! Compile one canonical GSPO rule. A single body-derived symbol table is
//! shared by the head, body and filters. Repeated atoms keep their positions.
use super::{
    Program,
    binding::Cell,
    filters::Check,
    rule_ir::{self, Token, Vocabulary},
    slot_plan::{self, Equality},
};

fn variable<K>(token: Token<K>) -> Option<K> {
    match token {
        Token::Variable(name) => Some(name),
        Token::Default | Token::Constant(_) => None,
    }
}

pub(super) fn slots<K: Copy, Eq: Equality<K>>(body: &[Token<K>]) -> Vec<K> {
    let mut occurrences = Vec::new();
    let mut i = 0;
    while i < body.len() {
        if let Some(name) = variable(body[i]) {
            occurrences.push(name);
        }
        i += 1;
    }
    slot_plan::allocate::<_, Eq>(&occurrences)
}

pub(super) fn unbound<K: Copy, Eq: Equality<K>>(slots: &[K], head: &[Token<K>]) -> Option<K> {
    let mut i = 0;
    while i < head.len() {
        if let Some(name) = variable(head[i])
            && slot_plan::find::<_, Eq>(slots, name).is_none()
        {
            return Some(name);
        }
        i += 1;
    }
    None
}

pub(super) enum InvalidFilter {
    Unbound,
    Unsupported,
}

pub(super) fn resolve<K: Copy, Eq: Equality<K>>(
    slots: &[K],
    name: K,
    op: K,
    iri: K,
    resource: K,
    literal: K,
) -> Result<(Check, usize), InvalidFilter> {
    let Some(index) = slot_plan::find::<_, Eq>(slots, name) else {
        return Err(InvalidFilter::Unbound);
    };
    match rule_ir::filter_kind::<_, Eq>(op, iri, resource, literal) {
        Some(kind) => Ok((kind, index)),
        None => Err(InvalidFilter::Unsupported),
    }
}

fn encode_body<K: Copy, Eq: Equality<K>, D: Vocabulary<K>>(
    terms: &D,
    slots: &[K],
    body: &[[Token<K>; 4]],
    default: u32,
) -> Option<Vec<[Cell; 4]>> {
    let mut rows = Vec::new();
    let mut i = 0;
    while i < body.len() {
        match rule_ir::encode_atom::<_, Eq, _>(terms, slots, &body[i], default) {
            Some(atom) => rows.push(atom),
            None => return None,
        }
        i += 1;
    }
    Some(rows)
}

#[expect(
    clippy::question_mark,
    reason = "Expose both failure branches to the pinned source proof"
)]
pub(super) fn lower<K: Copy, Eq: Equality<K>, D: Vocabulary<K>>(
    terms: &D,
    slots: &[K],
    head: &[Token<K>; 4],
    body: &[[Token<K>; 4]],
    filters: Vec<(Check, usize)>,
    default: u32,
) -> Option<Program> {
    let Some(head) = rule_ir::encode_atom::<_, Eq, _>(terms, slots, head, default) else {
        return None;
    };
    let Some(body) = encode_body::<_, Eq, _>(terms, slots, body, default) else {
        return None;
    };
    Some(Program {
        head,
        body,
        filters,
        variables: slots.len(),
    })
}
