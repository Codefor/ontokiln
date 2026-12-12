import Lean.Util.CollectAxioms
import Lean.Elab.Command
import crates.compiler.src.v4_materialize.AtomScanProof

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open RuleBinding RuleBinding.Source

namespace RuleRelation

variable {M K : Type} [DecidableEq K]

abbrev Values := alloc.vec.Vec Usize

/-- Standard map primitives. A mutable entry is a lens on one key. Neither
    push nor the interpretation of a missing lookup is an assumption. -/
structure MapLaw (m : buckets.Map M K) (read : M → K → Option Values) : Prop where
  new_map : m.new_map ⦃ s => ∀ k, read s k = none ⦄
  get_vec : ∀ s k, m.get_vec s k ⦃ v => v = read s k ⦄
  entry : ∀ s k, m.entry_or_default s k ⦃ r =>
    r.1 = (read s k).getD (alloc.vec.Vec.new Usize) ∧
    ∀ (v : Values) j, read (r.2 v) j = if k = j then some v else read s j ⦄

def positions (read : M → K → Option Values) (s : M) (k : K) : List Nat :=
  ((read s k).getD (alloc.vec.Vec.new Usize)).val.map UScalar.val

theorem store_of_map {api : buckets.Map M K} {read : M → K → Option Values}
    (law : MapLaw api read) :
    StoreContract (relation.BucketStore.Blanket api) (positions read) := by
  constructor
  · apply Aeneas.Std.WP.spec_mono law.new_map
    intro s h k
    rw [positions, h k]
    rfl
  · intro s k row room
    simp only [relation.BucketStore.Blanket.append]
    apply Aeneas.Std.WP.spec_bind (law.entry s k)
    rintro ⟨v, put⟩ ⟨hv, write⟩
    dsimp only at hv
    have fits : v.val.length < Usize.max := by
      simp only [positions, List.length_map] at room
      simpa only [hv] using room
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec v row fits)
    intro next appended
    rw [Aeneas.Std.WP.spec_ok]
    intro j
    unfold positions
    change ∀ w j, read (put w) j = if k = j then some w else read s j at write
    rw [write]
    by_cases h : k = j
    · subst j
      simp [appended, hv]
    · simp [h]
  · intro s k
    simp only [relation.BucketStore.Blanket.lookup]
    apply Aeneas.Std.WP.spec_bind (law.get_vec s k)
    intro got found
    rw [positions, ← found]
    cases got with
    | none => rw [Aeneas.Std.WP.spec_ok]; rfl
    | some v => simp [alloc.vec.Vec.deref]

/-- Instantiate the existing end-to-end scan theorem for both actual bucket
    adapters. The only container premise left is the standard map interface. -/
theorem map_build_and_match {S P : Type} {m : buckets.Map S U32} {n : buckets.Map P Pair}
    {one : S → U32 → Option Values} {two : P → Pair → Option Values}
    (ms : MapLaw m one) (ns : MapLaw n two)
    (rows : List Quad) (atom : Atom) (env : Slots) (room : rows.length ≤ Usize.max)
    (valid : RuleBinding.Source.Valid atom env) :
    (do
      let rel ← build (relation.BucketStore.Blanket m) (relation.BucketStore.Blanket n) rows
      AtomScan.run_indexed (relation.BucketStore.Blanket m) (relation.BucketStore.Blanket n)
        rel atom env) ⦃ hits =>
        ∀ q e, (q, e) ∈ hits ↔ q ∈ rows ∧ Exact (envOf env) e (coordinates atom q) ⦄ :=
  AtomScan.build_and_match_refines_scan (store_of_map ms) (store_of_map ns) rows atom env room valid

open Lean in
run_cmd do
  for n in [``store_of_map, ``map_build_and_match] do
    for dep in ← Lean.collectAxioms n do
      unless dep ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {dep}"

end RuleRelation
