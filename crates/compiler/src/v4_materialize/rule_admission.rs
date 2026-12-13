//! The seen-ID set belongs to the batch, not to any individual rule.
use super::{
    rule_batch::{self, Pass},
    rule_contract,
    rule_ir::Ids,
    slot_plan::Equality,
};

pub(super) trait Header<'a, K> {
    fn id(&'a self) -> K;
    fn body_len(&self) -> usize;
}

pub(super) enum Invalid<E> {
    Id,
    Arity,
    Rule(E),
}

struct Admission<S, K, T, F> {
    seen: S,
    empty: K,
    _equality: T,
    normalize: F,
}

impl<'a, K: Copy, T: Equality<K>, S: Ids<K>, I: Header<'a, K> + 'a, O, E, F: Pass<'a, I, O, E>>
    Pass<'a, I, O, Invalid<E>> for Admission<S, K, T, F>
{
    fn apply(&mut self, rule: &'a I) -> Result<O, Invalid<E>> {
        if !super::rule_ir::fresh_id::<_, T, _>(&mut self.seen, rule.id(), self.empty) {
            return Err(Invalid::Id);
        }
        if !rule_contract::body_size(rule.body_len()) {
            return Err(Invalid::Arity);
        }
        match self.normalize.apply(rule) {
            Ok(row) => Ok(row),
            Err(error) => Err(Invalid::Rule(error)),
        }
    }
}

pub(super) fn validate<
    'a,
    K: Copy,
    T: Equality<K>,
    S: Ids<K>,
    I: Header<'a, K>,
    O,
    E,
    F: Pass<'a, I, O, E>,
>(
    items: &'a [I],
    seen: S,
    empty: K,
    equality: T,
    normalize: F,
) -> Result<Vec<O>, Invalid<E>> {
    rule_batch::traverse(
        items,
        Admission {
            seen,
            empty,
            _equality: equality,
            normalize,
        },
    )
}
