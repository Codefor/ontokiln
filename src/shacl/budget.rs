//! Request-local reuse, recursion detection and admission for composed SHACL.

pub(super) enum Admission {
    DepthExceeded,
    WorkExceeded,
    Visit(usize),
}

#[inline]
pub(super) fn admit(depth: usize, max_depth: usize, visits: usize, max_visits: usize) -> Admission {
    if depth > max_depth {
        Admission::DepthExceeded
    } else if visits >= max_visits {
        Admission::WorkExceeded
    } else {
        Admission::Visit(visits + 1)
    }
}

// Immutable shapes/data are shared. All mutable state in this protocol
// belongs to one validation request. The body can re-enter for child keys.
pub(super) enum Stop {
    Cycle,
    Depth,
    Work,
}

pub(super) trait Session<K, R, E> {
    fn cached(&self, key: &K) -> Option<R>;
    fn enter(&mut self, key: &K) -> Option<usize>;
    fn charge(&mut self, next: usize);
    fn inner(&mut self, key: &K) -> Result<R, E>;
    fn leave(&mut self, key: &K);
    fn save(&mut self, key: K, result: &R);
    fn reject(reason: Stop) -> E;
}

pub(super) fn evaluate<K, R, E, C: Session<K, R, E>>(
    ctx: &mut C,
    key: K,
    max_depth: usize,
    visits: usize,
    max_visits: usize,
) -> Result<R, E> {
    if let Some(rows) = ctx.cached(&key) {
        return Ok(rows);
    }
    let Some(depth) = ctx.enter(&key) else {
        return Err(C::reject(Stop::Cycle));
    };
    let result = match admit(depth, max_depth, visits, max_visits) {
        Admission::DepthExceeded => Err(C::reject(Stop::Depth)),
        Admission::WorkExceeded => Err(C::reject(Stop::Work)),
        Admission::Visit(next) => {
            ctx.charge(next);
            ctx.inner(&key)
        }
    };
    ctx.leave(&key);
    if let Ok(rows) = &result {
        ctx.save(key, rows);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeMap, BTreeSet};

    #[derive(Default)]
    struct Visits {
        active: BTreeSet<u8>,
        cache: BTreeMap<u8, u8>,
        spent: usize,
    }

    impl Session<u8, u8, &'static str> for Visits {
        fn cached(&self, key: &u8) -> Option<u8> {
            self.cache.get(key).copied()
        }
        fn enter(&mut self, key: &u8) -> Option<usize> {
            self.active.insert(*key).then_some(self.active.len())
        }
        fn charge(&mut self, next: usize) {
            self.spent = next;
        }
        fn inner(&mut self, key: &u8) -> Result<u8, &'static str> {
            match key {
                1 => evaluate(self, 1, 1, self.spent, 1),
                2 => {
                    evaluate(self, 3, 2, self.spent, 2)?;
                    Err("body")
                }
                _ => Ok(*key),
            }
        }
        fn leave(&mut self, key: &u8) {
            assert!(self.active.remove(key));
        }
        fn save(&mut self, key: u8, result: &u8) {
            assert!(!self.active.contains(&key));
            assert!(self.cache.insert(key, *result).is_none());
        }
        fn reject(reason: Stop) -> &'static str {
            match reason {
                Stop::Cycle => "cycle",
                Stop::Depth => "depth",
                Stop::Work => "work",
            }
        }
    }

    #[test]
    fn unwind_owns_one_frame_and_keeps_completed_children() {
        let mut session = Visits::default();
        assert_eq!(evaluate(&mut session, 1, 1, 0, 1), Err("cycle"));
        assert!(session.active.is_empty() && session.cache.is_empty());
        assert_eq!(session.spent, 1);
        let mut session = Visits::default();
        assert_eq!(evaluate(&mut session, 2, 2, 0, 2), Err("body"));
        assert!(session.active.is_empty());
        assert_eq!(session.cache, BTreeMap::from([(3, 3)]));
        assert_eq!(session.spent, 2);
        assert_eq!(evaluate(&mut session, 3, 0, 2, 2), Ok(3));
        assert_eq!(evaluate(&mut session, 2, 1, 2, 2), Err("work"));
        assert_eq!(evaluate(&mut session, 2, 0, 2, 2), Err("depth"));
        assert!(session.active.is_empty());
        assert_eq!(session.spent, 2);
    }

    #[test]
    fn exact_limits_and_counter_exhaustion() {
        assert!(matches!(admit(2, 2, 4, 5), Admission::Visit(5)));
        assert!(matches!(admit(3, 2, 4, 5), Admission::DepthExceeded));
        assert!(matches!(admit(2, 2, 5, 5), Admission::WorkExceeded));
        assert!(matches!(
            admit(0, 0, usize::MAX, usize::MAX),
            Admission::WorkExceeded
        ));
    }
}
