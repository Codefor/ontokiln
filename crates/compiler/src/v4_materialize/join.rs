//! Depth-first evaluation through the production index and binding code.
use super::{
    binding::{Cell, atom_pattern, bind_atom, undo},
    filters::Check,
    head,
    relation::{BucketStore, IndexedRelation},
};
use ontokiln_pack::v4::Quad;
use std::collections::HashSet;

pub(super) trait Output {
    fn emit(&mut self, quad: Quad);
}

impl Output for HashSet<Quad> {
    #[inline]
    fn emit(&mut self, quad: Quad) {
        self.insert(quad);
    }
}

pub(super) enum Status {
    Done,
    UnboundFilter,
    UnboundHead,
    DefaultInTerm,
    InvalidKind,
}

// Keep the borrowed slices and stores explicit so extraction does not have to
// reconstruct nested loans across the recursive call.
#[expect(
    clippy::too_many_arguments,
    reason = "explicit borrows for source extraction"
)]
pub(super) fn evaluate<S: BucketStore<u32>, P: BucketStore<(u32, u32)>, O: Output>(
    head: &[Cell; 4],
    body: &[[Cell; 4]],
    checks: &[(Check, usize)],
    index: usize,
    pivot: usize,
    env: &mut [Option<u32>],
    all: &IndexedRelation<S, P>,
    delta: &IndexedRelation<S, P>,
    kinds: &[u8],
    output: &mut O,
) -> Status {
    if index == body.len() {
        return match head::evaluate(head, checks, env, kinds) {
            head::Decision::Skip => Status::Done,
            head::Decision::Emit(quad) => {
                output.emit(quad);
                Status::Done
            }
            head::Decision::UnboundFilter => Status::UnboundFilter,
            head::Decision::UnboundHead => Status::UnboundHead,
            head::Decision::DefaultInTerm => Status::DefaultInTerm,
            head::Decision::InvalidKind => Status::InvalidKind,
        };
    }
    let atom = &body[index];
    let bound = atom_pattern(atom, env);
    let relation = if index == pivot { delta } else { all };

    for &quad in relation.candidates(bound) {
        let (compatible, trail) = bind_atom(atom, quad, env);
        let status = if compatible {
            evaluate(
                head,
                body,
                checks,
                index + 1,
                pivot,
                env,
                all,
                delta,
                kinds,
                output,
            )
        } else {
            Status::Done
        };
        undo(trail, env);
        match status {
            Status::Done => {}
            error => return error,
        }
    }
    Status::Done
}

// A fixed predicate absent from the frontier cannot participate in any
// grounding of this pivot. Check before scanning even the first atom.
pub(super) fn active<S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    predicate: Cell,
    delta: &IndexedRelation<S, P>,
) -> bool {
    match predicate {
        Cell::Fixed(p) => delta.predicate_count(p) > 0,
        Cell::Var(_) => true,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "explicit borrows for source extraction"
)]
fn evaluate_pivot<S: BucketStore<u32>, P: BucketStore<(u32, u32)>, O: Output>(
    head: &[Cell; 4],
    body: &[[Cell; 4]],
    checks: &[(Check, usize)],
    pivot: usize,
    env: &mut [Option<u32>],
    all: &IndexedRelation<S, P>,
    delta: &IndexedRelation<S, P>,
    kinds: &[u8],
    output: &mut O,
) -> Status {
    if active(body[pivot][2], delta) {
        evaluate(head, body, checks, 0, pivot, env, all, delta, kinds, output)
    } else {
        Status::Done
    }
}

/// Feed every semi-naive pivot into the same output set.
#[expect(
    clippy::too_many_arguments,
    reason = "explicit borrows for source extraction"
)]
pub(super) fn all_pivots<S: BucketStore<u32>, P: BucketStore<(u32, u32)>, O: Output>(
    head: &[Cell; 4],
    body: &[[Cell; 4]],
    checks: &[(Check, usize)],
    env: &mut [Option<u32>],
    all: &IndexedRelation<S, P>,
    delta: &IndexedRelation<S, P>,
    kinds: &[u8],
    output: &mut O,
) -> Status {
    let mut pivot = 0;
    while pivot < body.len() {
        let status = evaluate_pivot(head, body, checks, pivot, env, all, delta, kinds, output);
        match status {
            Status::Done => {}
            error => return error,
        }
        pivot += 1;
    }
    Status::Done
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4_materialize::relation::Relation;
    use Cell::{Fixed as C, Var as V};

    #[test]
    fn only_the_pivot_uses_delta_and_failed_bindings_do_not_leak() {
        let g = u32::MAX;
        let mut all = Relation::new();
        let mut delta = Relation::new();
        // The first row writes ?x before failing on its repeated occurrence.
        all.insert([g, 0, 5, 1]);
        all.insert([g, 1, 5, 1]);
        all.insert([g, 2, 5, 2]);
        all.insert([g, 1, 6, 2]);
        all.insert([g, 2, 6, 3]);
        delta.insert([g, 2, 6, 3]);
        let mut env = [None; 2];
        let mut out = HashSet::new();
        let body = [[C(g), V(0), C(5), V(0)], [C(g), V(0), C(6), V(1)]];
        let status = evaluate(
            &[C(g), V(0), C(7), V(1)],
            &body,
            &[(Check::Iri, 1)],
            0,
            1,
            &mut env,
            &all,
            &delta,
            &[b'I'; 8],
            &mut out,
        );
        assert!(matches!(status, Status::Done));
        assert_eq!(out, HashSet::from([[g, 2, 7, 3]]));
        assert_eq!(env, [None; 2]);
    }

    #[test]
    fn fixed_pivot_requires_a_delta_predicate_and_variables_stay_live() {
        let g = u32::MAX;
        let mut all = Relation::new();
        let mut delta = Relation::new();
        all.insert([g, 0, 5, 1]);
        all.insert([g, 1, 6, 2]);
        delta.insert([g, 1, 6, 2]);
        assert!(!active(C(5), &delta));
        assert!(active(C(6), &delta));
        assert!(active(V(3), &delta));

        // A later, variable pivot must still expose the erroneous head.
        let mut env = [None; 4];
        let mut out = HashSet::new();
        let status = all_pivots(
            &[C(g), V(0), C(7), V(2)],
            &[[C(g), V(0), C(5), V(1)], [C(g), V(1), V(3), V(2)]],
            &[],
            &mut env,
            &all,
            &delta,
            b"IIIIIIIL",
            &mut out,
        );
        assert!(matches!(status, Status::InvalidKind));
        assert_eq!(env, [None; 4]);
        assert!(out.is_empty());
    }

    #[test]
    fn every_pivot_contributes_to_the_same_output() {
        let g = u32::MAX;
        let mut all = Relation::new();
        let mut delta = Relation::new();
        let first = [g, 0, 5, 2];
        let last = [g, 3, 6, 1];
        for q in [first, [g, 2, 6, 0], [g, 1, 5, 3], last] {
            all.insert(q);
        }
        delta.insert(first);
        delta.insert(last);
        let mut env = [None; 3];
        let mut out = HashSet::from([[g, 2, 7, 2]]);
        let status = all_pivots(
            &[C(g), V(0), C(7), V(2)],
            &[[C(g), V(0), C(5), V(1)], [C(g), V(1), C(6), V(2)]],
            &[],
            &mut env,
            &all,
            &delta,
            &[b'I'; 8],
            &mut out,
        );
        assert!(matches!(status, Status::Done));
        assert_eq!(
            out,
            HashSet::from([[g, 0, 7, 0], [g, 1, 7, 1], [g, 2, 7, 2]])
        );
        assert_eq!(env, [None; 3]);
    }

    #[test]
    fn a_bad_head_stops_evaluation_and_restores_the_bindings() {
        let g = u32::MAX;
        let mut relation = Relation::new();
        relation.insert([g, 0, 1, 2]);
        let mut env = [None];
        let mut out = HashSet::new();
        let status = evaluate(
            &[C(g), V(0), C(2), C(0)],
            &[[C(g), C(0), C(1), V(0)]],
            &[],
            0,
            0,
            &mut env,
            &relation,
            &relation,
            b"IIL",
            &mut out,
        );
        assert!(matches!(status, Status::InvalidKind));
        assert!(out.is_empty());
        assert_eq!(env, [None]);
    }
}
