//! Positive-rule saturation over an already indexed seed.
use super::{
    Program,
    frontier::{self, FactSet},
    index_plan,
    join::{self, Output, Status},
    relation::{BucketStore, IndexedRelation},
};
use ontokiln_pack::v4::Quad;

pub(super) struct Completed {
    pub(super) status: Status,
    pub(super) inferred: Vec<Quad>,
    pub(super) rounds: usize,
    pub(super) evaluations: usize,
}

pub(super) fn empty_slots(count: usize) -> Vec<Option<u32>> {
    let mut slots = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        slots.push(None);
        i += 1;
    }
    slots
}

pub(super) fn round<S: BucketStore<u32>, P: BucketStore<(u32, u32)>, F: Output>(
    program: &[Program],
    all: &IndexedRelation<S, P>,
    delta: &IndexedRelation<S, P>,
    kinds: &[u8],
    output: &mut F,
    evaluations: &mut usize,
) -> Status {
    let mut i = 0;
    while i < program.len() {
        let rule = &program[i];
        let mut env = empty_slots(rule.variables);
        let status = join::all_pivots(
            &rule.head,
            &rule.body,
            &rule.filters,
            &mut env,
            all,
            delta,
            kinds,
            output,
        );
        match status {
            Status::Done => {}
            error => return error,
        }
        // These diagnostic counters do not control saturation.
        *evaluations = evaluations.saturating_add(rule.body.len());
        i += 1;
    }
    Status::Done
}

fn close<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    program: &[Program],
    kinds: &[u8],
    mut known: F,
    mut all: IndexedRelation<S, P>,
    plan: index_plan::Plan,
) -> Completed {
    let mut inferred = Vec::new();
    let mut delta = None;
    let mut rounds = 0usize;
    let mut evaluations = 0usize;
    if !program.is_empty() {
        loop {
            rounds = rounds.saturating_add(1);
            let mut output = F::empty();
            let status = match &delta {
                None => round(program, &all, &all, kinds, &mut output, &mut evaluations),
                Some(front) => round(program, &all, front, kinds, &mut output, &mut evaluations),
            };
            match status {
                Status::Done => {}
                error => {
                    return Completed {
                        status: error,
                        inferred,
                        rounds,
                        evaluations,
                    };
                }
            }
            let Some(upcoming) =
                frontier::advance_with(&mut known, &mut all, &mut inferred, output, plan)
            else {
                break;
            };
            delta = Some(upcoming);
        }
    }
    Completed {
        status: Status::Done,
        inferred,
        rounds,
        evaluations,
    }
}

pub(super) fn run<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    program: &[Program],
    kinds: &[u8],
    initial: &[Quad],
) -> (Completed, usize) {
    let plan = index_plan::for_program(program);
    let (known, all) = frontier::seed_with::<I, F, S, P>(initial, plan);
    let explicit = all.len();
    (close(program, kinds, known, all, plan), explicit)
}

pub(super) fn checked<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    program: &[Program],
    kinds: &[u8],
    initial: &[Quad],
) -> Option<(Completed, usize)> {
    if !super::rule_contract::accepts(program) {
        return None;
    }
    Some(run::<I, F, S, P>(program, kinds, initial))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4_materialize::binding::Cell::{Fixed, Var};
    use std::collections::{HashMap, HashSet};

    #[test]
    fn indexes_the_seed_once_and_keeps_advancing_until_the_frontier_is_empty() {
        let g = Fixed(u32::MAX);
        let atom = |s, p, o| [g, Var(s), Fixed(p), Var(o)];
        let rules = [
            Program {
                head: atom(0, 6, 1),
                body: vec![atom(0, 5, 1)],
                filters: vec![],
                variables: 2,
            },
            Program {
                head: atom(0, 7, 2),
                body: vec![atom(0, 4, 1), atom(1, 6, 2)],
                filters: vec![],
                variables: 3,
            },
            Program {
                head: atom(0, 7, 1),
                body: vec![atom(0, 7, 1)],
                filters: vec![],
                variables: 2,
            },
            Program {
                head: atom(0, 8, 1),
                body: vec![atom(0, 8, 1)],
                filters: vec![],
                variables: 2,
            },
        ];
        let first = [u32::MAX, 0, 4, 1];
        let second = [u32::MAX, 1, 5, 2];
        let (closed, explicit) = run::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(
            &rules,
            &[b'I'; 9],
            &[first, second, first],
        );
        assert!(matches!(closed.status, Status::Done));
        assert_eq!(explicit, 2);
        assert_eq!(closed.inferred, [[u32::MAX, 1, 6, 2], [u32::MAX, 0, 7, 2]]);
        assert_eq!((closed.rounds, closed.evaluations), (3, 15));
        let controlled = super::super::saturation_control::run::<
            _,
            HashSet<Quad>,
            HashMap<_, _>,
            HashMap<_, _>,
        >(&rules, &[b'I'; 9], &[first, second, first], &|| Ok(()))
        .unwrap();
        assert!(matches!(controlled.status, Status::Done));
        assert_eq!(controlled.inferred, closed.inferred);
        assert_eq!((controlled.rounds, controlled.evaluations), (3, 15));
    }
    #[test]
    fn invalid_grounding_ends_the_run_with_an_error_even_after_a_successful_round() {
        let g = Fixed(u32::MAX);
        let rules = [
            Program {
                head: [g, Var(0), Fixed(4), Var(1)],
                body: vec![[g, Var(0), Fixed(1), Var(1)]],
                filters: vec![],
                variables: 2,
            },
            Program {
                head: [g, Var(0), Var(1), Fixed(0)],
                body: vec![[g, Var(0), Fixed(4), Var(1)]],
                filters: vec![],
                variables: 2,
            },
        ];
        let (closed, explicit) = run::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(
            &rules,
            b"IILII",
            &[[u32::MAX, 0, 1, 2]],
        );
        assert_eq!(explicit, 1);
        assert!(matches!(closed.status, Status::InvalidKind));
        assert_eq!(closed.rounds, 2);
        // The private solver can retain its log for this witness. The
        // materializer returns the status as an error before building a Pack.
        assert_eq!(closed.inferred, [[u32::MAX, 0, 4, 2]]);
        let controlled = super::super::saturation_control::run::<
            _,
            HashSet<Quad>,
            HashMap<_, _>,
            HashMap<_, _>,
        >(&rules, b"IILII", &[[u32::MAX, 0, 1, 2]], &|| Ok(()));
        assert_eq!(
            controlled.err().unwrap().to_string(),
            "RULE_INVALID: derived quad has invalid RDF term kinds"
        );
    }
}
