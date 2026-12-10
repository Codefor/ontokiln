import RuleRust

/-! Refinement of the real candidate cursor from a selected row-ID bucket or
a full relation scan. Bucket lookup and completeness are separate obligations. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas

namespace RuleCandidates

abbrev Cursor := candidates.Candidates
abbrev Quad := Aeneas.Std.Array U32 4#usize

def selected (rows : Slice Quad) (bucket : Option (Slice Usize)) : List Quad :=
  match bucket with
  | none => rows.val
  | some ids => ids.val.map (fun i => rows.val[i.val]?.getD default)

def Valid (rows : Slice Quad) (bucket : Option (Slice Usize)) : Prop :=
  ∀ ids, bucket = some ids → ∀ i ∈ ids.val, i.val < rows.val.length

private abbrev next :=
  candidates.Candidates.Insts.CoreIterTraitsIteratorIteratorSharedAArrayU324.next

def pending (c : Cursor) : List Quad :=
  (selected c.rows c.index).drop c.cursor.val

private theorem finish (s : Cursor) (i : Usize) (okRow : i.val < s.rows.val.length)
    (col : s.cursor.val < Usize.max)
    (hit : (selected s.rows s.index)[s.cursor.val]? = s.rows.val[i.val]?) :
    (do
      let pos ← s.cursor + 1#usize
      let q ← Slice.index_usize s.rows i
      Result.ok (some q, { s with cursor := pos })) ⦃ out =>
        out.2.rows = s.rows ∧ out.2.index = s.index ∧
        (∃ q, out.1 = some q ∧ pending s = q :: pending out.2) ⦄ := by
  step as ⟨pos, hp⟩
  apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec s.rows i okRow)
  intro q hq
  rw [Aeneas.Std.WP.spec_ok]
  refine ⟨rfl, rfl, q, rfl, ?_⟩
  have eq : (selected s.rows s.index)[s.cursor.val]? = some q := by
    simpa [List.getElem?_eq_getElem okRow, hq] using hit
  have existsAt : s.cursor.val < (selected s.rows s.index).length := by
    by_contra! no
    rw [List.getElem?_eq_none (by omega)] at eq
    cases eq
  dsimp [pending]
  rw [hp, List.drop_eq_getElem_cons existsAt]
  have eq' : (selected s.rows s.index)[s.cursor.val] = q := by
    simpa only [List.getElem?_eq_getElem existsAt, Option.some.injEq] using eq
  rw [eq']

theorem next_correct (s : Cursor) (valid : Valid s.rows s.index) :
    next s ⦃ out =>
      out.2.rows = s.rows ∧ out.2.index = s.index ∧
      match out.1 with
      | none => pending s = []
      | some q => pending s = q :: pending out.2 ⦄ := by
  unfold next candidates.Candidates.Insts.CoreIterTraitsIteratorIteratorSharedAArrayU324.next
  have adapt (m : Result ((Option Quad) × Cursor))
      (good : m ⦃ out => out.2.rows = s.rows ∧ out.2.index = s.index ∧
        (∃ q, out.1 = some q ∧ pending s = q :: pending out.2) ⦄) :
      m ⦃ out => out.2.rows = s.rows ∧ out.2.index = s.index ∧
        match out.1 with
        | none => pending s = []
        | some q => pending s = q :: pending out.2 ⦄ := by
    apply Aeneas.Std.WP.spec_mono good
    rintro r ⟨hq, hi, q, rfl', hs⟩
    refine ⟨hq, hi, ?_⟩
    rw [rfl']
    exact hs
  cases h : s.index with
  | none =>
    simp only [Aeneas.Std.bind_ok]
    change (if s.cursor ≥ Slice.len s.rows
      then Result.ok (none, { s with index := none })
      else do
        let row ← Result.ok s.cursor
        let pos ← s.cursor + 1#usize
        let q ← Slice.index_usize s.rows row
        Result.ok (some q, { s with index := none, cursor := pos })) ⦃ _ ⦄
    simp only [Aeneas.Std.bind_ok]
    split
    · rename_i over
      rw [Aeneas.Std.WP.spec_ok]
      have exhausted : s.rows.val.length ≤ s.cursor.val := by scalar_tac
      simp [pending, selected, h, exhausted]
    · rename_i more
      have row : s.cursor.val < s.rows.val.length := by scalar_tac
      have len := Slice.length_ineq s.rows
      have f := finish s s.cursor row (by scalar_tac) (by simp [selected, h])
      convert adapt _ f using 1 <;> simp [h]
      funext out
      cases out.1 <;> rfl
  | some ids =>
    simp only [Aeneas.Std.bind_ok]
    change (if s.cursor ≥ Slice.len ids
      then Result.ok (none, { s with index := some ids })
      else do
        let row ← Slice.index_usize ids s.cursor
        let pos ← s.cursor + 1#usize
        let q ← Slice.index_usize s.rows row
        Result.ok (some q, { s with index := some ids, cursor := pos })) ⦃ _ ⦄
    split
    · rename_i over
      rw [Aeneas.Std.WP.spec_ok]
      have exhausted : ids.val.length ≤ s.cursor.val := by scalar_tac
      simp [pending, selected, h, exhausted]
    · rename_i more
      have inside : s.cursor.val < ids.val.length := by scalar_tac
      have len := Slice.length_ineq ids
      apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec ids s.cursor inside)
      intro row eq
      have okRow := valid ids h row (eq ▸ List.getElem_mem inside)
      have hit : (selected s.rows s.index)[s.cursor.val]? = s.rows.val[row.val]? := by
        simp [selected, h, List.getElem?_eq_getElem inside, ← eq, List.getElem?_eq_getElem okRow]
      have f := finish s row okRow (by scalar_tac) hit
      convert adapt _ f using 1 <;> simp [h]
      funext out
      cases out.1 <;> rfl

private def drain : Nat → Cursor → Result (List Quad)
  | 0, _ => .fail .assertionFailure
  | n + 1, state => do
    let (head, after) ← next state
    match head with
    | none => .ok []
    | some q => do
      let tail ← drain n after
      .ok (q :: tail)

private theorem drain_correct (fuel : Nat) (c : Cursor) (valid : Valid c.rows c.index)
    (enough : (pending c).length < fuel) :
    drain fuel c ⦃ out => out = pending c ⦄ := by
  induction fuel generalizing c with
  | zero => omega
  | succ fuel ih =>
    unfold drain
    apply Aeneas.Std.WP.spec_bind (next_correct c valid)
    rintro ⟨head, after⟩ ⟨rows, idx, rest⟩
    dsimp only at rows idx rest
    cases head with
    | none =>
      change (Result.ok []) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact rest.symm
    | some q =>
      have split : pending c = q :: pending after := rest
      have decreases : (pending after).length < fuel := by
        rw [split, List.length_cons] at enough
        omega
      apply Aeneas.Std.WP.spec_bind (ih after (by simpa [rows, idx] using valid) decreases)
      intro tail out
      rw [Aeneas.Std.WP.spec_ok, out]
      exact split.symm

def run (rows : Slice Quad) (bucket : Option (Slice Usize)) : Result (List Quad) := do
  let c ← candidates.Candidates.new rows bucket
  drain ((selected rows bucket).length + 1) c

/-- Draining the production iterator visits the entire bucket, in its order
and with its multiplicities. An absent bucket means scan the full relation. -/
theorem candidates_exhaust_exactly (rows : Slice Quad) (bucket : Option (Slice Usize))
    (valid : Valid rows bucket) : run rows bucket ⦃ out => out = selected rows bucket ⦄ := by
  unfold run candidates.Candidates.new
  rw [Aeneas.Std.bind_ok]
  have post := drain_correct ((selected rows bucket).length + 1)
    ⟨rows, bucket, 0#usize⟩ valid (by simp [pending])
  simpa [pending] using post

/-- info: 'RuleCandidates.candidates_exhaust_exactly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candidates_exhaust_exactly

end RuleCandidates
