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
