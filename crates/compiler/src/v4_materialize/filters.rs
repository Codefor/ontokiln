//! Check the completed binding before instantiating the rule head.

#[derive(Clone, Copy)]
pub(super) enum Check {
    Iri,
    Resource,
    Literal,
}

pub(super) enum Decision {
    Accept,
    Reject,
    Unbound,
}

#[inline]
pub(super) fn kind_at(kinds: &[u8], term: u32) -> u8 {
    let id = term as usize;
    if id < kinds.len() { kinds[id] } else { b'D' }
}

#[inline]
pub(super) fn holds(check: Check, tag: u8) -> bool {
    match check {
        Check::Iri => tag == b'I',
        Check::Resource => tag == b'I' || tag == b'B',
        Check::Literal => tag == b'L',
    }
}

#[inline]
pub(super) fn evaluate(filters: &[(Check, usize)], env: &[Option<u32>], kinds: &[u8]) -> Decision {
    let mut i = 0;
    while i < filters.len() {
        let (check, slot) = filters[i];
        let binding = env[slot];
        let Some(term) = binding else {
            return Decision::Unbound;
        };
        if !holds(check, kind_at(kinds, term)) {
            return Decision::Reject;
        }
        i += 1;
    }
    Decision::Accept
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_filters_must_pass_and_the_first_failure_wins() {
        let kinds = [b'I', b'B', b'L'];
        let env = [Some(0), Some(1), Some(2), None, Some(u32::MAX)];
        assert!(matches!(evaluate(&[], &env, &kinds), Decision::Accept));
        assert!(matches!(
            evaluate(
                &[(Check::Iri, 0), (Check::Resource, 1), (Check::Literal, 2)],
                &env,
                &kinds
            ),
            Decision::Accept
        ));
        assert!(matches!(
            evaluate(
                &[(Check::Iri, 0), (Check::Iri, 1), (Check::Resource, 3)],
                &env,
                &kinds
            ),
            Decision::Reject
        ));
        assert!(matches!(
            evaluate(
                &[(Check::Iri, 0), (Check::Resource, 3), (Check::Iri, 1)],
                &env,
                &kinds
            ),
            Decision::Unbound
        ));
        assert!(matches!(
            evaluate(&[(Check::Resource, 4)], &env, &kinds),
            Decision::Reject
        ));
    }
}
