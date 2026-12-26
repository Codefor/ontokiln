//! Request-scoped saturation using the existing indexed rule primitives.
use super::{
    Program,
    binding::{Cell, atom_pattern, bind_atom, undo},
    bucket_key::Key,
    frontier::{self, FactSet},
    index_plan,
    join::{Output, Status, evaluate},
    relation::{BucketStore, IndexedRelation},
    saturation::{Completed, empty_slots},
};
use crate::v4::PrepareCheck;
use anyhow::{Result, ensure};
use ontokiln_pack::v4::Quad;

const SCAN_WINDOW: usize = 256;

struct Visits<'a> {
    check: PrepareCheck<'a>,
    left: usize,
}

impl<'a> Visits<'a> {
    fn new(check: PrepareCheck<'a>) -> Self {
        Self { check, left: 0 }
    }

    fn poll(&mut self) -> Result<()> {
        (self.check)()?;
        self.left = SCAN_WINDOW;
        Ok(())
    }

    fn step(&mut self) -> Result<()> {
        if self.left == 0 {
            self.poll()?;
        }
        self.left -= 1;
        Ok(())
    }
}

struct Checked<'a, S, P> {
    rule: &'a Program,
    all: &'a IndexedRelation<S, P>,
    first: usize,
    kinds: &'a [u8],
}

impl<S: BucketStore<u32>, P: BucketStore<(u32, u32)>> Checked<'_, S, P> {
    fn evaluate(
        &self,
        index: usize,
        pivot: usize,
        env: &mut [Option<u32>],
        output: &mut impl Output,
        visits: &mut Visits<'_>,
    ) -> Result<Status> {
        let rule = self.rule;
        let atom = &rule.body[index];
        let next = index + 1;
        let leaf = next == rule.body.len();
        let bound = atom_pattern(atom, env);
        let rows = self.all.candidates(bound);
        let rows = if index == pivot {
            rows.suffix(self.first)
        } else {
            rows
        };
        for &quad in rows {
            visits.step()?;
            let (matches, edits) = bind_atom(atom, quad, env);
            let outcome = if !matches {
                Ok(Status::Done)
            } else if leaf {
                // This terminal call evaluates the rule head without scanning a relation.
                Ok(evaluate(
                    &rule.head,
                    &rule.body,
                    &rule.filters,
                    next,
                    pivot,
                    env,
                    self.all,
                    self.all,
                    self.kinds,
                    output,
                ))
            } else {
                self.evaluate(next, pivot, env, output, visits)
            };
            // Restore the frame even if a nested candidate observed a stop.
            undo(edits, env);
            match outcome? {
                Status::Done => {}
                error => return Ok(error),
            }
        }
        Ok(Status::Done)
    }
}

fn controlled_rule<S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    rule: &Program,
    env: &mut [Option<u32>],
    all: &IndexedRelation<S, P>,
    first: usize,
    kinds: &[u8],
    output: &mut impl Output,
    visits: &mut Visits<'_>,
) -> Result<Status> {
    let evaluation = Checked {
        rule,
        all,
        first,
        kinds,
    };
    for pivot in 0..rule.body.len() {
        visits.step()?;
        let active = match rule.body[pivot][2] {
            Cell::Fixed(predicate) => all
                .select(Key::Predicate(predicate))
                .suffix(first)
                .next()
                .is_some(),
            Cell::Var(_) => true,
        };
        if active {
            match evaluation.evaluate(0, pivot, env, output, visits)? {
                Status::Done => {}
                error => return Ok(error),
            }
        }
    }
    Ok(Status::Done)
}

pub(super) fn run<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    program: &[Program],
    kinds: &[u8],
    initial: &[Quad],
    check: PrepareCheck<'_>,
) -> Result<Completed> {
    ensure!(
        super::rule_contract::accepts(program),
        "RULE_INVALID: inconsistent encoded rule program"
    );
    check()?;
    let plan = index_plan::for_program(program);
    let (mut known, mut all) = frontier::seed_checked::<S, P>(initial, plan, check)?;
    let mut visits = Visits::new(check);
    let mut inferred = Vec::new();
    let mut rounds = 0usize;
    let mut evaluations = 0usize;
    let mut first = 0;
    if !program.is_empty() {
        loop {
            visits.poll()?;
            rounds = rounds.saturating_add(1);
            let mut output = F::empty();
            for rule in program {
                let mut env = empty_slots(rule.variables);
                let status =
                    controlled_rule(rule, &mut env, &all, first, kinds, &mut output, &mut visits)?;
                super::rule_status(status)?;
                evaluations = evaluations.saturating_add(rule.body.len());
            }
            check()?;
            let Some(next) = frontier::advance_checked(
                &mut known,
                &mut all,
                &mut inferred,
                output,
                plan,
                check,
            )?
            else {
                break;
            };
            first = next;
        }
    }
    check()?;
    Ok(Completed {
        status: Status::Done,
        inferred,
        rounds,
        evaluations,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4_materialize::{
        binding::Cell::{Fixed as C, Var as V},
        relation::Relation,
    };
    use std::collections::HashSet;

    #[test]
    fn controlled_nested_scan_stops_and_restores_every_binding() {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        let g = u32::MAX;
        let mut all = Relation::new();
        for object in 1..=512 {
            all.insert([g, 0, 5, object]);
        }
        let first = all.len();
        all.insert([g, 7, 4, 0]);
        for (last, expected) in [(V(2), 254), (V(1), 0)] {
            let rule = Program {
                head: [C(g), V(0), C(6), last],
                body: vec![[C(g), V(0), C(4), V(1)], [C(g), V(1), C(5), last]],
                filters: vec![],
                variables: 3,
            };
            let checks = AtomicUsize::new(0);
            let check = || {
                anyhow::ensure!(checks.fetch_add(1, Relaxed) == 0, "nested scan stopped");
                Ok(())
            };
            let mut env = [None; 3];
            let mut emitted = HashSet::new();
            let stopped = controlled_rule(
                &rule,
                &mut env,
                &all,
                first,
                &[b'I'; 513],
                &mut emitted,
                &mut Visits::new(&check),
            );
            assert_eq!(stopped.err().unwrap().to_string(), "nested scan stopped");
            assert_eq!(env, [None; 3]);
            assert_eq!(emitted.len(), expected);
            for object in 1..=expected as u32 {
                assert!(emitted.contains(&[g, 7, 6, object]));
            }
            assert_eq!(checks.load(Relaxed), 2);
        }
    }
}
