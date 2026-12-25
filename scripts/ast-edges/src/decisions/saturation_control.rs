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
        let (mut known, mut all) = frontier::seed_checked::<S, P>(initial, plan, check)?;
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
                let Some(upcoming) = frontier::advance_checked(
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

    let frontier = "crates/compiler/src/v4_materialize/frontier.rs";
    let parsed = syn::parse_file(&std::fs::read_to_string(frontier).unwrap()).unwrap();
    let width = unique(parsed.items.iter().filter_map(|item| match item {
        syn::Item::Const(c) if c.ident == "FRONTIER_WINDOW" => Some(&*c.expr),
        _ => None,
    }), "rule frontier window");
    emit("ruleFrontierWindow : Nat", width, &[]);
    let reserve = body(frontier, "reserve_frontier");
    let reserve_sites = Sites::new(&reserve);
    let gate = reserve_sites.condition(parse_quote!({
        check()?;
        known.reserve(rows, additional, check)?;
    }));
    assert_eq!(reserve, parse_quote!({
        if #gate {
            check()?;
            known.reserve(rows, additional, check)?;
        }
        Ok(())
    }), "review {frontier} reserve_frontier");
    emit("ruleFrontierReserveGate (fresh : Nat) : Bool", gate, &[
        (parse_quote!(additional), "fresh"),
        (parse_quote!(FRONTIER_WINDOW), "ruleFrontierWindow"),
    ]);
    println!("def ruleFrontierReservation (fresh : Nat) (live : Bool) : Nat :=");
    println!("  if ruleFrontierReserveGate fresh && live then fresh else 0");
    let rebuild = body(frontier, "KnownRows::reserve");
    let Some(syn::Stmt::Expr(Expr::If(fits), _)) = rebuild.stmts.get(1) else {
        panic!("missing current capacity check in {frontier}");
    };
    let fits = &fits.cond;
    assert_eq!(rebuild, parse_quote!({
        let Some(required) = rows.len().checked_add(additional) else {
            return Ok(());
        };
        if #fits {
            return Ok(());
        }
        let hasher = &self.hasher;
        let hash = |&id: &usize| hasher.hash_one(rows[id]);
        let mut replacement = HashTable::new();
        if replacement.try_reserve(required, hash).is_err() {
            return Ok(());
        }
        let mut position = 0;
        for chunk in rows.chunks(FRONTIER_WINDOW) {
            check()?;
            for &quad in chunk {
                replacement.insert_unique(hasher.hash_one(quad), position, hash);
                position += 1;
            }
        }
        check()?;
        self.table = replacement;
        Ok(())
    }), "review {frontier} KnownRows::reserve");
    emit("ruleKnownRebuildFits (required capacity : Nat) : Bool", fits, &[
        (parse_quote!(required), "required"),
        (parse_quote!(self.table.capacity()), "capacity"),
    ]);
    println!("def ruleKnownRebuildRequest (occupied fresh capacity limit : Nat) : Option Nat :=");
    println!("  let required := occupied + fresh");
    println!("  if decide (limit < required) || ruleKnownRebuildFits required capacity then none else some required");
    println!("def ruleKnownRebuildRows (left : Nat) (live : Bool) : Nat :=");
    println!("  if live then min left ruleFrontierWindow else 0");
    let relation = "crates/compiler/src/v4_materialize/relation.rs";
    fixed(relation, "IndexedRelation::rows", "{ &self.rows }");
    fixed(frontier, "KnownRows::new", r#"{
        Self { table: HashTable::with_capacity(rows), hasher: RandomState::new(), }
    }"#);
    let seed = body(frontier, "KnownRows::seed");
    let seed_sites = Sites::new(&seed);
    let seed_position = seed_sites.local("position");
    assert_eq!(seed, parse_quote!({
        let hasher = &self.hasher;
        let entry = self.table.entry(
            hasher.hash_one(quad),
            |&id| rows[id] == quad,
            |&id| hasher.hash_one(rows[id]),
        );
        match entry {
            Entry::Occupied(_) => false,
            Entry::Vacant(entry) => {
                let position = #seed_position;
                entry.insert(position);
                true
            }
        }
    }), "review {frontier} KnownRows::seed");
    emit("ruleKnownSeedPosition (count : Nat) : Nat", seed_position, &[
        (parse_quote!(rows.len()), "count"),
    ]);
    fixed(frontier, "KnownRows::contains", r#"{
        self.table.find(self.hasher.hash_one(quad), |&id| rows[id] == quad).is_some()
    }"#);
    let append = body(frontier, "KnownRows::insert");
    let append_sites = Sites::new(&append);
    let append_position = append_sites.local("position");
    assert_eq!(append, parse_quote!({
        let hasher = &self.hasher;
        let position = #append_position;
        self.table.insert_unique(hasher.hash_one(quad), position, |&id| {
            hasher.hash_one(rows[id])
        });
    }), "review {frontier} KnownRows::insert");
    emit("ruleKnownAppendPosition (count : Nat) : Nat", append_position, &[
        (parse_quote!(rows.len()), "count"),
    ]);
    fixed(frontier, "seed_checked", r#"{
        let mut known = KnownRows::new(rows.len());
        let mut all = IndexedRelation::new();
        for chunk in rows.chunks(FRONTIER_WINDOW) {
            check()?;
            for &quad in chunk {
                if known.seed(quad, all.rows()) {
                    all.insert_with(quad, plan);
                }
            }
        }
        Ok((known, all))
    }"#);
    println!("def ruleSeedRows (left : Nat) (live : Bool) : Nat :=");
    println!("  if live then min left ruleFrontierWindow else 0");
    fixed(frontier, "novel_checked", r#"{
        let mut rows = F::drain(emitted);
        let mut new = Vec::new();
        for (i, row) in std::iter::from_fn(|| F::next(&mut rows)).enumerate() {
            if i.is_multiple_of(FRONTIER_WINDOW) {
                check()?;
            }
            if !known.contains(row, existing) {
                new.push(row);
            }
        }
        Ok(new)
    }"#);
    fixed(frontier, "install_checked", r#"{
        let mut upcoming = IndexedRelation::new();
        for (i, q) in rows.into_iter().enumerate() {
            if i.is_multiple_of(FRONTIER_WINDOW) {
                check()?;
            }
            known.insert(q, all.rows());
            all.insert_with(q, plan);
            upcoming.insert_with(q, plan);
            inferred.push(q);
        }
        Ok(upcoming)
    }"#);
    fixed(frontier, "take_head", r#"{
        let mut head = heads.peek_mut()?;
        let Reverse((q, i, end)) = *head;
        let next = i + 1;
        if next < end {
            *head = Reverse((rows[next], next, end));
        } else {
            PeekMut::pop(head);
        }
        Some(q)
    }"#);
    fixed(frontier, "advance_checked", r#"{
        let mut new = novel_checked(known, all.rows(), emitted, check)?;
        if new.is_empty() {
            return Ok(None);
        }
        reserve_frontier(known, all.rows(), new.len(), check)?;
        if new.len() <= FRONTIER_WINDOW {
            check()?;
            new.sort_unstable();
            return Ok(Some(install_checked(
                new, plan, known, all, inferred, check,
            )?));
        }
        let mut heads = BinaryHeap::new();
        let mut start = 0;
        for chunk in new.chunks_mut(FRONTIER_WINDOW) {
            check()?;
            chunk.sort_unstable();
            let end = start + chunk.len();
            heads.push(Reverse((chunk[0], start, end)));
            start = end;
        }
        let ordered = std::iter::from_fn(|| take_head(&new, &mut heads));
        Ok(Some(install_checked(
            ordered, plan, known, all, inferred, check,
        )?))
    }"#);
    println!("def ruleFrontierContinue (processed : Nat) (live : Bool) : Bool :=");
    println!("  if processed % ruleFrontierWindow = 0 then live else true");
    println!("def ruleFrontierRows (left : Nat) : Nat := min left ruleFrontierWindow");
    println!("def ruleFrontierCursor (i endOfRun : Nat) : Option Nat :=");
    println!("  if i + 1 < endOfRun then some (i + 1) else none");
}
