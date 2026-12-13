//! Normalize public Rule IR spelling, keeping the RDF codec at the boundary.
use super::{rule_contract, rule_ir, slot_plan};
use rule_ir::Place;

pub(super) trait Codec<K, Term, Text, E> {
    fn bytes(value: &K) -> &[u8];
    fn copy(value: K) -> Text;
    fn parse(value: K) -> Result<Term, E>;
    fn kind(term: &Term) -> u8;
    fn emit(term: &Term) -> Text;
}

pub(super) enum Invalid<E> {
    Default,
    Variable,
    Term(E),
    Predicate,
    NotResource,
}

fn starts_variable(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes[0] == b'?'
}

pub(super) fn normalize<K: Copy, P, O, E, Eq: slot_plan::Equality<K>, C: Codec<K, P, O, E>>(
    place: Place,
    value: K,
    default: K,
) -> Result<O, Invalid<E>> {
    if Eq::same(value, default) {
        return if rule_ir::allows_default(place) {
            Ok(C::copy(value))
        } else {
            Err(Invalid::Default)
        };
    }
    let bytes = C::bytes(&value);
    if rule_contract::variable_name(bytes) {
        return Ok(C::copy(value));
    }
    if starts_variable(bytes) {
        return Err(Invalid::Variable);
    }
    let term = match C::parse(value) {
        Ok(term) => term,
        Err(error) => return Err(Invalid::Term(error)),
    };
    if rule_ir::allows_constant(place, C::kind(&term)) {
        Ok(C::emit(&term))
    } else if matches!(place, Place::Predicate) {
        Err(Invalid::Predicate)
    } else {
        Err(Invalid::NotResource)
    }
}

pub(super) fn row<K: Copy, P, O, E, Eq: slot_plan::Equality<K>, C: Codec<K, P, O, E>>(
    cells: &[K; 4],
    default: K,
) -> Result<[O; 4], Invalid<E>> {
    let g = normalize::<_, _, _, _, Eq, C>(Place::Graph, cells[0], default)?;
    let s = normalize::<_, _, _, _, Eq, C>(Place::Subject, cells[1], default)?;
    let p = normalize::<_, _, _, _, Eq, C>(Place::Predicate, cells[2], default)?;
    let o = normalize::<_, _, _, _, Eq, C>(Place::Object, cells[3], default)?;
    Ok([g, s, p, o])
}

pub(super) fn token<K: Copy, P, O, E, Eq: slot_plan::Equality<K>, C: Codec<K, P, O, E>>(
    value: K,
    default: K,
) -> rule_ir::Token<K> {
    if Eq::same(value, default) {
        rule_ir::Token::Default
    } else if rule_contract::variable_name(C::bytes(&value)) {
        rule_ir::Token::Variable(value)
    } else {
        rule_ir::Token::Constant(value)
    }
}
