//! Fix the production candidate routes, rollback and frontier stop gates.
use super::*;

#[rustfmt::skip]
pub(super) fn extract() {
    let file = "crates/compiler/src/v4_materialize/saturation_control.rs";
    let parsed = syn::parse_file(&std::fs::read_to_string(file).unwrap()).unwrap();
    let width = unique(parsed.items.iter().filter_map(|item| match item {
        syn::Item::Const(c) if c.ident == "SCAN_WINDOW" => Some(&*c.expr),
        _ => None,
    }), "saturation visit window");
    emit("saturationWindow : Nat", width, &[]);
    fixed(file, "Visits::new", r#"{
        Self { check, left: 0 }
    }"#);
    fixed(file, "Visits::poll", r#"{
        (self.check)()?;
        self.left = SCAN_WINDOW;
        Ok(())
    }"#);
    fixed(file, "Visits::step", r#"{
        if self.left == 0 {
            self.poll()?;
        }
        self.left -= 1;
        Ok(())
    }"#);
    fixed(file, "Checked::evaluate", r#"{
        let rule = self.rule;
        let atom = &rule.body[index];
        let next = index + 1;
        let leaf = next == rule.body.len();
        let bound = atom_pattern(atom, env);
        let relation = if index == pivot { self.delta } else { self.all };
        for &quad in relation.candidates(bound) {
            visits.step()?;
            let (matches, edits) = bind_atom(atom, quad, env);
            let outcome = if !matches {
                Ok(Status::Done)
            } else if leaf {
                Ok(evaluate(
                    &rule.head,
                    &rule.body,
                    &rule.filters,
                    next,
                    pivot,
                    env,
                    self.all,
                    self.delta,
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
    }"#);
    fixed(file, "controlled_rule", r#"{
        let evaluation = Checked {
            rule,
            all,
            delta,
            kinds,
        };
        for pivot in 0..rule.body.len() {
            visits.step()?;
            if active(rule.body[pivot][2], delta) {
                match evaluation.evaluate(0, pivot, env, output, visits)? {
                    Status::Done => {}
                    error => return Ok(error),
                }
            }
        }
        Ok(Status::Done)
    }"#);
    fixed(file, "run", r#"{
        ensure!(
            super::rule_contract::accepts(program),
            "RULE_INVALID: inconsistent encoded rule program"
        );
        check()?;
        let plan = index_plan::for_program(program);
        let (mut known, mut all) = frontier::seed_with::<I, F, S, P>(initial, plan);
        let mut visits = Visits::new(check);
        let mut inferred = Vec::new();
        let mut rounds = 0usize;
        let mut evaluations = 0usize;
        let mut previous = None;
        if !program.is_empty() {
            loop {
                visits.poll()?;
                rounds = rounds.saturating_add(1);
                let mut output = F::empty();
                let front = previous.as_ref().unwrap_or(&all);
                for rule in program {
                    let mut env = empty_slots(rule.variables);
                    let status =
                        controlled_rule(rule, &mut env, &all, front, kinds, &mut output, &mut visits)?;
                    super::rule_status(status)?;
                    evaluations = evaluations.saturating_add(rule.body.len());
                }
                check()?;
                let Some(upcoming) =
                    frontier::advance_with(&mut known, &mut all, &mut inferred, output, plan)
                else {
                    break;
                };
                previous = Some(upcoming);
            }
        }
        check()?;
        Ok(Completed {
            status: Status::Done,
            inferred,
            rounds,
            evaluations,
        })
    }"#);
    println!("def visitStep (left : Nat) (live : Bool) : Option Nat :=");
    println!("  if left = 0 then if live then some (saturationWindow - 1) else none");
    println!("  else some (left - 1)");
    println!("def advanceRuleFrontier (roundDone live : Bool) : Bool := roundDone && live");
}
