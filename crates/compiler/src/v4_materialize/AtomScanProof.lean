import crates.compiler.src.v4_materialize.BindingProof
import crates.compiler.src.v4_materialize.CandidatesProof

/-! Compose source-verified candidate traversal and atom binding. This proof
driver enumerates one atom, not the production rule-level recursive evaluator. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open RuleBinding RuleBinding.Source

namespace AtomScan

abbrev Hit := Quad × Env Usize U32

private def collect (atom : Atom) (env : Slots) : List Quad → Result (List Hit)
  | [] => .ok []
  | q :: tail => do
    let ((accepts, _), extended) ← binding.bind_atom atom q env
    let hits ← collect atom env tail
    if accepts then .ok ((q, envOf extended) :: hits) else .ok hits

private theorem collects_exactly (atom : Atom) (env : Slots) (valid : RuleBinding.Source.Valid atom env)
    (qs : List Quad) :
    collect atom env qs ⦃ hits =>
      ∀ q e, (q, e) ∈ hits ↔ q ∈ qs ∧ Exact (envOf env) e (coordinates atom q) ⦄ := by
  induction qs with
  | nil => simp [collect]
  | cons a rest ih =>
    unfold collect
    apply Aeneas.Std.WP.spec_bind (bind_atom_correct atom a env valid)
    rintro ⟨⟨accepts, _⟩, ext⟩ h
    apply Aeneas.Std.WP.spec_bind ih
    intro hits hHit
    cases accepts
    · simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.WP.spec_ok]
      intro q e
      rw [hHit]
      constructor
      · rintro ⟨hi, exactMatch⟩
        exact ⟨List.mem_cons_of_mem _ hi, exactMatch⟩
      · rintro ⟨hi, exactMatch⟩
        rcases List.mem_cons.mp hi with rfl | memRest
        · have unifiable : Unifiable (envOf env) (coordinates atom q) :=
            ⟨e, exactMatch.1, exactMatch.2.1⟩
          cases h.1.mpr unifiable
        · exact ⟨memRest, exactMatch⟩
    · simp only [↓reduceIte, Aeneas.Std.WP.spec_ok]
      intro q e
      have exactHead := h.2 rfl
      constructor
      · intro yes
        rcases List.mem_cons.mp yes with same | later
        · cases same
          exact ⟨List.mem_cons_self, exactHead⟩
        · obtain ⟨mem, witness⟩ := (hHit _ _).mp later
          exact ⟨List.mem_cons_of_mem _ mem, witness⟩
      · rintro ⟨hi, witness⟩
        rcases List.mem_cons.mp hi with rfl | later
        · exact List.mem_cons.mpr (.inl (Prod.ext rfl (exact_unique witness exactHead)))
        · exact List.mem_cons_of_mem _ ((hHit _ _).mpr ⟨later, witness⟩)

def run (rows : Slice Quad) (bucket : Option (Slice Usize)) (atom : Atom) (env : Slots) :
    Result (List Hit) := do
  let qs ← RuleCandidates.run rows bucket
  collect atom env qs

/-- A bucket is adequate when it contains all rows that can extend the
incoming binding. This is an obligation for the relation's index producer. -/
def Adequate (rows : Slice Quad) (bucket : Option (Slice Usize)) (atom : Atom) (env : Slots) :=
  ∀ q ∈ rows.val, Unifiable (envOf env) (coordinates atom q) →
    q ∈ RuleCandidates.selected rows bucket

private theorem selected_subset (rows : Slice Quad) (bucket : Option (Slice Usize))
    (valid : RuleCandidates.Valid rows bucket) :
    RuleCandidates.selected rows bucket ⊆ rows.val := by
  cases bucket with
  | none => exact fun _ => id
  | some ids =>
    intro q present
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp present
    have ok := valid ids rfl i hi
    have read : rows.val[i.val] = q := by simpa [List.getElem?_eq_getElem ok] using eq
    exact read ▸ List.getElem_mem ok

/-- The actual iterator and binding calls produce exactly the relation's
matches when the chosen bucket is adequate and holds valid row IDs. -/
theorem atom_scan_refines_relation (rows : Slice Quad) (bucket : Option (Slice Usize))
    (atom : Atom) (env : Slots) (valid : RuleBinding.Source.Valid atom env)
    (inBounds : RuleCandidates.Valid rows bucket) (adequate : Adequate rows bucket atom env) :
    run rows bucket atom env ⦃ hits =>
      ∀ q e, (q, e) ∈ hits ↔ q ∈ rows.val ∧ Exact (envOf env) e (coordinates atom q) ⦄ := by
  unfold run
  apply Aeneas.Std.WP.spec_bind (RuleCandidates.candidates_exhaust_exactly rows bucket inBounds)
  intro qs equal
  subst qs
  apply Aeneas.Std.WP.spec_mono (collects_exactly atom env valid _)
  intro hs spec q e
  rw [spec]
  constructor
  · rintro ⟨found, matched⟩
    exact ⟨selected_subset rows bucket inBounds found, matched⟩
  · rintro ⟨present, matched⟩
    exact ⟨adequate q present ⟨e, matched.1, matched.2.1⟩, matched⟩

/-- info: 'AtomScan.atom_scan_refines_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms atom_scan_refines_relation

end AtomScan
