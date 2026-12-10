import crates.compiler.src.v4_materialize.BindingProof
import crates.compiler.src.v4_materialize.CandidatesProof
import crates.compiler.src.v4_materialize.RelationProof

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

private theorem coord_at (atom : Atom) (q : Quad) (i : Fin 4) :
    (decode (atCell atom i.val), MaterializationBucket.field q i.val) ∈ coordinates atom q := by
  apply List.mem_iff_getElem?.mpr
  refine ⟨i.val, List.getElem?_zip_eq_some.mpr ?_⟩
  simp [atCell, MaterializationBucket.field]

private theorem unifiable_follows (pat : Pattern) (atom : Atom) (q : Quad) (env : Slots)
    (resolved : ∀ i : Fin 4, atBinding pat i.val = valueOf env (atCell atom i.val))
    (valid : Unifiable (envOf env) (coordinates atom q)) : RuleRelation.Follows pat q := by
  obtain ⟨result, keeps, covers⟩ := valid
  have follows (i : Fin 4) :
      MaterializationBucket.Allows (atBinding pat i.val) (MaterializationBucket.field q i.val) := by
    intro term h
    rw [resolved i] at h
    have exactCoord := covers _ (coord_at atom q i)
    unfold valueOf at h
    cases tag : decode (atCell atom i.val) with
    | fixed old =>
      rw [tag] at h exactCoord
      exact exactCoord.symm.trans (Option.some.inj h)
    | var slot =>
      rw [tag] at h exactCoord
      exact Option.some.inj (exactCoord.symm.trans (keeps slot term h))
  exact ⟨follows ⟨1, by decide⟩, follows ⟨2, by decide⟩, follows ⟨3, by decide⟩⟩

/-- Proof driver that uses the actual pattern, index lookup, cursor and binding.
It does not use the Rust recursive multi-atom evaluation loop. -/
def run_indexed {S P : Type} (m : relation.BucketStore S U32)
    (n : relation.BucketStore P RuleRelation.Pair)
    (rel : relation.IndexedRelation S P) (atom : Atom) (env : Slots) : Result (List Hit) := do
  let pattern ← binding.atom_pattern atom env
  let state ← relation.IndexedRelation.candidates m n rel pattern
  let qs ← RuleCandidates.drain ((RuleCandidates.selected state.rows state.index).length + 1) state
  collect atom env qs

/-- With a valid maintained index and the declared store laws, actual Rust
pattern resolution, lookup, traversal and binding have exactly the same
single-atom matches as scanning every row. No caller-supplied adequacy premise. -/
theorem indexed_atom_refines_scan {S P : Type} {m : relation.BucketStore S U32}
    {n : relation.BucketStore P RuleRelation.Pair} {contentsS : S → U32 → List Nat}
    {contentsP : P → RuleRelation.Pair → List Nat}
    (ms : RuleRelation.StoreContract m contentsS) (ns : RuleRelation.StoreContract n contentsP)
    (rel : relation.IndexedRelation S P) (atom : Atom) (env : Slots)
    (indices : RuleRelation.WellIndexed contentsS contentsP rel)
    (validSlots : RuleBinding.Source.Valid atom env) :
    run_indexed m n rel atom env ⦃ hits =>
      ∀ q e, (q, e) ∈ hits ↔ q ∈ rel.rows.val ∧ Exact (envOf env) e (coordinates atom q) ⦄ := by
  unfold run_indexed
  apply Aeneas.Std.WP.spec_bind (atom_pattern_correct atom env validSlots)
  intro pat resolved
  apply Aeneas.Std.WP.spec_bind (RuleRelation.candidates_correct ms ns rel pat indices)
  rintro state ⟨sameRows, starts, valid, complete⟩
  have pending : RuleCandidates.pending state = RuleCandidates.selected state.rows state.index := by
    simp [RuleCandidates.pending, starts]
  have fuel : (RuleCandidates.pending state).length <
      (RuleCandidates.selected state.rows state.index).length + 1 := by simp [pending]
  apply Aeneas.Std.WP.spec_bind (RuleCandidates.drain_correct _ state valid fuel)
  intro qs scanned
  rw [pending] at scanned
  subst qs
  apply Aeneas.Std.WP.spec_mono (collects_exactly atom env validSlots _)
  intro hits spec q e
  rw [spec]
  constructor
  · rintro ⟨present, exactMatch⟩
    have inside := selected_subset state.rows state.index valid present
    exact ⟨sameRows ▸ inside, exactMatch⟩
  · rintro ⟨present, exactMatch⟩
    exact ⟨complete q present (unifiable_follows pat atom q env resolved
      ⟨e, exactMatch.1, exactMatch.2.1⟩), exactMatch⟩

/-- The initial four-map invariant follows from the actual constructor and
insertions. No trusted pre-built index or separate adequate-bucket assumption. -/
theorem build_and_match_refines_scan {S P : Type} {m : relation.BucketStore S U32}
    {n : relation.BucketStore P RuleRelation.Pair} {contentsS : S → U32 → List Nat}
    {contentsP : P → RuleRelation.Pair → List Nat}
    (ms : RuleRelation.StoreContract m contentsS) (ns : RuleRelation.StoreContract n contentsP)
    (rows : List Quad) (atom : Atom) (env : Slots) (room : rows.length ≤ Usize.max)
    (validSlots : RuleBinding.Source.Valid atom env) :
    (do
      let rel ← RuleRelation.build m n rows
      run_indexed m n rel atom env) ⦃ hits =>
        ∀ q e, (q, e) ∈ hits ↔ q ∈ rows ∧ Exact (envOf env) e (coordinates atom q) ⦄ := by
  apply Aeneas.Std.WP.spec_bind (RuleRelation.build_correct ms ns rows room)
  rintro rel ⟨kept, indices⟩
  simpa only [kept] using indexed_atom_refines_scan ms ns rel atom env indices validSlots

/-- info: 'AtomScan.build_and_match_refines_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms build_and_match_refines_scan

/-- info: 'AtomScan.indexed_atom_refines_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms indexed_atom_refines_scan

/-- info: 'AtomScan.atom_scan_refines_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms atom_scan_refines_relation

end AtomScan
