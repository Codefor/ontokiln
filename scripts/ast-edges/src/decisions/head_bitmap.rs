use super::*;

pub(super) fn extract() {
    let core = "crates/compiler/src/v4_materialize/governed.rs";
    let items = syn::parse_file(&std::fs::read_to_string(core).unwrap())
        .unwrap()
        .items;
    let cutoff = unique(
        items.iter().filter_map(|item| match item {
            syn::Item::Const(item) if item.ident == "HEAD_BITMAP_AT" => Some(item.expr.as_ref()),
            _ => None,
        }),
        "rule head bitmap floor",
    );
    emit("headBitmapFloor : Nat", cutoff, &[]);
    let charge = body(core, "head_bitmap_charge");
    assert_eq!(charge.stmts.len(), 1);
    emit(
        "headBitmapCharge (words rows : Nat) : Nat",
        tail(&charge),
        &[(parse_quote!(words), "words"), (parse_quote!(rows), "rows")],
    );
    fixed(
        core,
        "head_bitmap_cutoff",
        "{ words.saturating_sub(heads).max(HEAD_BITMAP_AT) }",
    );
    fixed(
        core,
        "bitmap_probe_upper",
        r#"{
        let cutoff = head_bitmap_cutoff(words, heads) as u64;
        if words == 0 || heads < 2 {
            head_probe_upper(attempts, capacity)
        } else if words <= heads {
            0
        } else if capacity < cutoff || attempts <= cutoff {
            head_probe_upper(attempts, capacity)
        } else {
            head_probe_upper(attempts, cutoff) + u128::from(head_bitmap_charge(words as u64, capacity))
        }
    }"#,
    );
    println!(
        "def headBitmapCutoff (words heads : Nat) : Nat := max (words - heads) headBitmapFloor
def headBitmapUpper (attempts capacity words heads : Nat) : Nat :=
  let cutoff := headBitmapCutoff words heads
  if words = 0 ∨ heads < 2 then headProbeUpper attempts capacity
  else if words ≤ heads then 0
  else if capacity < cutoff ∨ attempts ≤ cutoff then headProbeUpper attempts capacity
  else headProbeUpper attempts cutoff + headBitmapCharge words capacity"
    );
    bucket_projection(core);

    let slot = body(core, "head_bitmap_slot");
    let Expr::If(alternative) = tail(&slot) else {
        panic!("review rule bitmap address");
    };
    assert_eq!(slot.stmts.len(), 1);
    assert_eq!(*alternative.cond, parse_quote!(word < heads));
    assert_eq!(alternative.then_branch, parse_quote!({ word }));
    let Some((_, other)) = &alternative.else_branch else {
        panic!("missing displaced bitmap word");
    };
    let address = term(
        other,
        &[
            (parse_quote!(heads), "heads"),
            (parse_quote!(scratch), "scratch"),
            (parse_quote!(word), "word"),
        ],
    );
    println!(
        "def headBitmapSlot (heads scratch word : Nat) : Nat := if word < heads then word else {address}"
    );
    fixed(core, "head_bitmap_mask", "{ 1 << (object % 32) }");
    println!(
        "def headBitmapMask (object : Nat) : BitVec 32 := 1#32 <<< (object % 32)
def headBitmapFresh (word : BitVec 32) (object : Nat) : Bool := word &&& headBitmapMask object != 0
def headBitmapClear (word : BitVec 32) (object : Nat) : BitVec 32 := word &&& ~~~(headBitmapMask object)"
    );

    fixed(
        core,
        "common_head_prefix",
        r#"{
        let [g, s, p, _] = program[0].head;
        let [Cell::Fixed(g), Cell::Fixed(s), Cell::Fixed(p)] = [g, s, p] else {
            return false;
        };
        program.iter().skip(1).all(|rule| {
            matches!(
                rule.head,
                [Cell::Fixed(graph), Cell::Fixed(subject), Cell::Fixed(predicate), _]
                    if graph == g && subject == s && predicate == p
            )
        })
    }"#,
    );
    let prepare = body(core, "Prepared::prepare");
    let sites = Sites::new(&prepare);
    assert_eq!(
        *sites.local("head_bitmap_words"),
        parse_quote!(
            if matches!(output, Output::Inferred) && common_head_prefix(&program) {
                (pack.term_count() + extra.len()).div_ceil(32)
            } else {
                0
            }
        )
    );
    let task = unique(
        sites.exprs.into_iter().filter_map(|e| match e {
            Expr::Struct(s) if s.path.is_ident("Task") => Some(s),
            _ => None,
        }),
        "prepared task",
    );
    let input = unique(
        task.fields.iter().filter(|f| match &f.member {
            syn::Member::Named(name) => name == "head_bitmap_words",
            _ => false,
        }),
        "prepared bitmap capacity",
    );
    assert_eq!(input.expr, parse_quote!(head_bitmap_words));
    println!(
        "abbrev HeadBitmapPrefix := Option Nat × Option Nat × Option Nat
def headBitmapPrefix (first : HeadBitmapPrefix) (rest : List HeadBitmapPrefix) : Bool :=
  match first with
  | (some g, some s, some p) =>
    rest.all fun row =>
      match row with
      | (some graph, some subject, some pred) => decide (graph = g ∧ subject = s ∧ pred = p)
      | _ => false
  | _ => false
def headBitmapWords (terms extra : Nat) : Nat := (terms + extra + 31) / 32"
    );
    // The checked derive path charges before this call and clears a bit
    // only after a successful append. The loop reads the same GSPO column
    // as a fresh probe and leaves every tuple in its original position.
    fixed(
        core,
        "Execution::install_head_bitmap",
        r#"{
        let words = self.task.head_bitmap_words;
        let heads = self.plan.heads;
        let base = (self.plan.scratch_bytes / 4) as usize;
        self.memory.charge(charge)?;
        for word in 0..words {
            let slot = head_bitmap_slot(heads, base, word);
            self.memory.slots()[slot] = u32::MAX;
        }
        for row in 0..self.count as usize {
            let object = self.memory.data()[base + 5 * row + 4] as usize;
            let slot = head_bitmap_slot(heads, base, object / 32);
            self.memory.slots()[slot] &= !head_bitmap_mask(object);
        }
        self.head_bitmap = true;
        Ok(())
    }"#,
    );
}

fn bucket_projection(core: &str) {
    let b = body(core, "bucket_segment_cap");
    let ceil = if b == parse_quote!({ span.div_ceil(heads).min(length) }) {
        "(span + heads - 1) / heads"
    } else if b == parse_quote!({ (span / heads).min(length) }) {
        "span / heads"
    } else {
        panic!("review head bucket segment division");
    };
    println!("def headBucketSegment (span length heads : Nat) : Nat := min ({ceil}) length");
    let bucket = body(core, "bucket");
    let factor = term(
        match tail(&bucket) {
            Expr::Binary(modulo) if matches!(modulo.op, syn::BinOp::Rem(_))
                && *modulo.right == parse_quote!(len) => {
                let Expr::Paren(cast) = modulo.left.as_ref() else {
                    panic!("review head bucket conversion");
                };
                let Expr::Cast(cast) = cast.expr.as_ref() else {
                    panic!("review head bucket conversion");
                };
                assert_eq!(*cast.ty, parse_quote!(usize));
                let Expr::MethodCall(product) = cast.expr.as_ref() else {
                    panic!("review head bucket multiply");
                };
                assert_eq!(*product.receiver, parse_quote!(value));
                assert_eq!(product.method, "wrapping_mul");
                assert_eq!(product.args.len(), 1);
                &product.args[0]
            }
            _ => panic!("review head bucket mapping"),
        },
        &[],
    );
    fixed(core, "hash", "{ q.into_iter().fold(0u32, |h, x| h.wrapping_mul(16777619) ^ x) }");
    let derive = body(core, "Execution::derive");
    assert_eq!(
        *Sites::new(&derive).local("index"),
        parse_quote!(bucket(hash(q), self.plan.heads))
    );
    let pack = "crates/pack/src/v4/matching_kernel.rs";
    fixed("crates/pack/src/v4/index_selection.rs", "select_index", r#"{
        if predicate {
            if subject { 0 } else { 1 }
        } else if object {
            2
        } else {
            0
        }
    }"#);
    fixed(pack, "key", r#"{
        match order {
            1 => [q[2], q[3], q[1], q[0]],
            2 => [q[3], q[1], q[2], q[0]],
            _ => [q[1], q[2], q[3], q[0]],
        }
    }"#);
    fixed(pack, "Matches::physical_at", r#"{
        if offset >= self.end - self.cursor {
            return None;
        }
        let id = self.permutation[self.cursor + offset] as usize;
        let row = self.quads[id];
        eligible(self.query, row, self.asserted, id).then_some((id, row))
    }"#);
    fixed(pack, "matching", r#"{
        let order = index_selection::select_index(
            query.subject.is_some(),
            query.predicate.is_some(),
            query.object.is_some(),
        );
        let (permutation, a, b, c) = match order {
            1 => (pos, query.predicate, query.object, query.subject),
            2 => (osp, query.object, query.subject, query.predicate),
            _ => (spo, query.subject, query.predicate, query.object),
        };
        let (start, end) = range(quads, permutation, order, a, b, c);
        Matches {
            quads,
            permutation,
            asserted,
            cursor: start,
            end,
            query,
        }
    }"#);
    fixed(pack, "before", r#"{
        if a[0] != b[0] {
            a[0] < b[0]
        } else if a[1] != b[1] {
            a[1] < b[1]
        } else if a[2] != b[2] {
            a[2] < b[2]
        } else if inclusive {
            matching_bounds::upper_keeps(a[3], b[3])
        } else {
            a[3] < b[3]
        }
    }"#);
    println!(
        "def headBucketFactor : Nat := {factor}
def headBucketKey (salt object heads : Nat) : Nat :=
  (((salt ^^^ object) * headBucketFactor) % 2^32) % heads
def headBucketPackKey (subjectBound : Bool) (g s p o : Nat) : Nat × Nat × Nat × Nat :=
  if subjectBound then (s, p, o, g) else (p, o, s, g)
def headBucketHalf (length : Nat) : Nat := length / 2
def headBucketTight (attempts capacity words heads cap : Nat) : Nat :=
  min (headBitmapUpper attempts capacity words heads)
      (headProbeUpper attempts (min (headBitmapCutoff words heads) cap) +
        headBitmapCharge words capacity)"
    );
    fixed(core, "head_interval_cap", r#"{
        if length == 0 {
            return Some(0);
        }
        let (_, [_, _, _, first]) = rows.physical_at(start)?;
        let (_, [_, _, _, last]) = rows.physical_at(start + length - 1)?;
        let span = u64::from(last).checked_sub(u64::from(first))? + 1;
        if span > 2 * length as u64 && length > 1 && *splits != 0 {
            *splits -= 1;
            let midpoint = length / 2;
            return head_interval_cap(rows, start, midpoint, heads, splits)?.checked_add(
                head_interval_cap(rows, start + midpoint, length - midpoint, heads, splits)?,
            );
        }
        Some(bucket_segment_cap(span, length as u64, heads))
    }"#);
    fixed(core, "Task::bitmap_work_upper", r#"{
        let words = self.head_bitmap_words;
        let original = bitmap_probe_upper(attempts, capacity, words, heads);
        let cutoff = head_bitmap_cutoff(words, heads) as u64;
        if words > heads
            && heads > 1
            && capacity >= cutoff
            && attempts > cutoff
            && heads.is_power_of_two()
            && let Some(cap) = self.head_bucket_cap(heads)
        {
            let install = u128::from(head_bitmap_charge(words as u64, capacity));
            return original.min(head_probe_upper(attempts, cutoff.min(cap)) + install);
        }
        original
    }"#);
    fixed(core, "Task::head_bucket_cap", r#"{
        let mut splits = 16;
        let mut cap = 0u64;
        for (r, rule) in self.program.iter().enumerate() {
            let increment = match rule.head[3] {
                Cell::Fixed(_) => 1,
                Cell::Var(v) => {
                    let (_, atom) = rule
                        .body
                        .iter()
                        .enumerate()
                        .filter(|(i, atom)| {
                            !self.dynamic[r][*i]
                                && matches!(atom[3], Cell::Var(slot) if slot == v)
                                && matches!(atom[2], Cell::Fixed(_))
                        })
                        .min_by_key(|(i, _)| self.widths[r][*i])?;
                    let [_, s, p, _] = atom.map(|cell| match cell {
                        Cell::Fixed(id) => Some(id),
                        Cell::Var(_) => None,
                    });
                    let rows = self.pack.matching(s, p, None, None, View::Closure);
                    head_interval_cap(&rows, 0, rows.size_hint().1?, heads as u64, &mut splits)?
                }
            };
            cap = cap.checked_add(increment)?;
        }
        Some(cap)
    }"#);
}
