//! Select secondary posting lists once per compiled rule set. Predicate
//! postings also serve the delta guard, independently of candidate selection.
use super::{Program, binding::Cell, bucket_key, rule_contract};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Plan {
    pub(super) subject: bool,
    pub(super) sp: bool,
    pub(super) po: bool,
}

impl Plan {
    pub(super) fn full() -> Self {
        Self {
            subject: true,
            sp: true,
            po: true,
        }
    }

    // A relation may never start reading a partial bucket, even if a
    // future caller changes the write plan halfway through a build.
    pub(super) fn retain(&mut self, other: Self) {
        self.subject &= other.subject;
        self.sp &= other.sp;
        self.po &= other.po;
    }

    pub(super) fn available(self, key: bucket_key::Key) -> bucket_key::Key {
        use bucket_key::Key;
        match key {
            Key::Subject(_) if !self.subject => Key::All,
            Key::SubjectPredicate(_, _) if !self.sp => Key::All,
            Key::PredicateObject(_, _) if !self.po => Key::All,
            _ => key,
        }
    }

    fn include(&mut self, key: bucket_key::Key) {
        use bucket_key::Key;
        match key {
            Key::Subject(_) => self.subject = true,
            Key::SubjectPredicate(_, _) => self.sp = true,
            Key::PredicateObject(_, _) => self.po = true,
            Key::Predicate(_) | Key::All => {}
        }
    }
}

// Only presence matters to choose(). Bind a variable exactly when an
// earlier atom mentions its slot, including in the graph column.
fn marker(body: &[[Cell; 4]], end: usize, cell: Cell) -> Option<u32> {
    match cell {
        Cell::Fixed(_) => Some(0),
        Cell::Var(slot) => {
            let mut i = 0;
            while i < end {
                if rule_contract::binds_atom(&body[i], slot) {
                    return Some(0);
                }
                i += 1;
            }
            None
        }
    }
}

fn add_body(plan: &mut Plan, body: &[[Cell; 4]]) {
    let mut i = 0;
    while i < body.len() {
        let atom = &body[i];
        plan.include(bucket_key::choose(
            marker(body, i, atom[1]),
            marker(body, i, atom[2]),
            marker(body, i, atom[3]),
        ));
        i += 1;
    }
}

pub(super) fn for_program(program: &[Program]) -> Plan {
    let mut plan = Plan {
        subject: false,
        sp: false,
        po: false,
    };
    let mut i = 0;
    while i < program.len() {
        add_body(&mut plan, &program[i].body);
        i += 1;
    }
    plan
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4_materialize::{join::Status, relation::Relation, saturation};
    use Cell::{Fixed, Var};
    use ontokiln_pack::v4::{DEFAULT_GRAPH as G, Quad};
    use std::collections::{HashMap, HashSet};

    fn rule(body: Vec<[Cell; 4]>) -> Program {
        Program {
            head: body[0],
            body,
            filters: vec![],
            variables: 4,
        }
    }

    #[test]
    fn key_priority_uses_only_bindings_before_the_atom() {
        for mask in 0..8 {
            let term = |i: usize| {
                if mask & (1 << i) != 0 {
                    Fixed(7)
                } else {
                    Var(0)
                }
            };
            // Repeated slots in the same atom are still unbound at lookup.
            let actual = for_program(&[rule(vec![[Var(0), term(0), term(1), term(2)]])]);
            assert_eq!(
                (actual.subject, actual.sp, actual.po),
                (matches!(mask, 1 | 5), matches!(mask, 3 | 7), mask == 6)
            );
        }
        let g = [Var(0), Var(1), Fixed(2), Var(2)];
        let by_graph = [Fixed(G), Var(0), Fixed(2), Var(3)];
        let by_object = [Fixed(G), Var(3), Fixed(2), Var(1)];
        let by_subject = [Fixed(G), Fixed(1), Var(0), Var(2)];
        assert_eq!(
            for_program(&[
                rule(vec![g, by_graph]),
                rule(vec![g, by_object]),
                rule(vec![by_subject])
            ]),
            Plan::full()
        );
    }

    #[test]
    fn a_partial_index_cannot_be_reenabled_by_dense_inserts() {
        let mut rows = Relation::new();
        let first = [G, 1, 2, 3];
        let last = [G, 4, 5, 6];
        rows.insert_with(first, for_program(&[]));
        rows.insert(last);
        for pattern in [
            [None, Some(1), None, None],
            [None, Some(1), Some(2), None],
            [None, None, Some(2), Some(3)],
        ] {
            assert_eq!(
                rows.candidates(pattern).copied().collect::<Vec<_>>(),
                [first, last]
            );
        }
        assert_eq!(rows.predicate_count(2), 1);
        assert_eq!(rows.candidates([None, None, Some(5), None]).count(), 1);
    }

    #[test]
    fn both_join_orders_match_naive_closure_on_every_two_node_input() {
        let atom = |x, p, y| [Fixed(G), Var(x), Fixed(p), Var(y)];
        let edge = atom(0, 2, 1);
        let reach = atom(0, 3, 1);
        let step = atom(1, 2, 2);
        let rows: Vec<Quad> = (0..8).map(|i| [G, i % 2, 2 + i / 4, i / 2 % 2]).collect();
        for reversed in [false, true] {
            let mut body = vec![reach, step];
            if reversed {
                body.reverse();
            }
            let rules = [
                Program {
                    head: reach,
                    body: vec![edge],
                    filters: vec![],
                    variables: 2,
                },
                Program {
                    head: atom(0, 3, 2),
                    body,
                    filters: vec![],
                    variables: 3,
                },
            ];
            let plan = for_program(&rules);
            assert_eq!(
                (plan.subject, plan.sp, plan.po),
                (false, !reversed, reversed)
            );
            for mask in 0..256 {
                let seed: Vec<_> = rows
                    .iter()
                    .enumerate()
                    .filter_map(|(i, q)| (mask & (1 << i) != 0).then_some(*q))
                    .collect();
                let mut expected = HashSet::from_iter(seed.iter().copied());
                loop {
                    let old = expected.len();
                    for &[_, y, p, z] in &seed {
                        if p != 2 {
                            continue;
                        }
                        expected.insert([G, y, 3, z]);
                        for x in 0..2 {
                            if expected.contains(&[G, x, 3, y]) {
                                expected.insert([G, x, 3, z]);
                            }
                        }
                    }
                    if old == expected.len() {
                        break;
                    }
                }
                let (done, _) =
                    saturation::checked::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(
                        &rules, &[b'I'; 4], &seed,
                    )
                    .unwrap();
                assert!(matches!(done.status, Status::Done));
                assert_eq!(seed.len() + done.inferred.len(), expected.len());
                assert_eq!(
                    seed.into_iter()
                        .chain(done.inferred)
                        .collect::<HashSet<_>>(),
                    expected
                );
            }
        }
    }
}
