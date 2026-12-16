import src.engine.BudgetDeliveryProof

/-! Derived BGP results are computed from the Pack and the current overlay.
A SELECT with a malformed solution fails as a whole. A CONSTRUCT omits
invalid statements. Template-generated fresh blanks are outside this fragment. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas
open RDF RDF.Algebra RDF.Derived RDF.Image Lifecycle
open DatasetRoute DatasetRoute.Extra

namespace DerivedRead

private theorem filtered {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = some ys) : xs.filterMap f = ys := by
  induction (List.mapM_eq_some_iff_forall₂.mp ok) with
  | nil => rfl
  | cons h rest ih => simp [h, ih (List.mapM_eq_some_iff_forall₂.mpr rest)]

private theorem map_perm {α β : Type} (f : α → Option β) {xs ys : List α} (p : xs.Perm ys) :
    Option.Rel List.Perm (xs.mapM f) (ys.mapM f) := by
  have fail : xs.mapM f = none ↔ ys.mapM f = none := by
    simp only [List.mapM_eq_none_iff, p.mem_iff]
  cases a : xs.mapM f with
  | none => rw [fail.mp a]; exact .none
  | some x =>
    cases b : ys.mapM f with
    | none => rw [a] at fail; exact absurd (fail.mpr b) (by simp)
    | some y =>
      rw [← filtered f xs x a, ← filtered f ys y b]
      exact .some (p.filterMap f)

private def term (row : Row) : Slot → Option Term
  | .fixed t => some t
  | .var x => row.lookup x

private theorem without_index (r : Row) (n : Nat) (s : Slot) :
    RDF.Derived.resolve "" n r (part s) = term r s := by cases s <;> rfl

private def instantiate (ts : List (Slot × Slot × Slot)) (r : Row) :=
  ts.filterMap fun (s,p,o) => statement (term r s) (term r p) (term r o)

private theorem templates (ts : List (Slot × Slot × Slot)) (xs : Bag) :
    construct "" (ts.map fun (s,p,o) => ⟨part s, part p, part o⟩) xs =
      xs.flatMap (instantiate ts) := by
  unfold construct
  generalize 0 = n
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, ih, List.flatMap_cons]
    simp [instantiate, List.filterMap_map, without_index]

theorem output_perm (q : Query) {xs ys : Bag} (p : xs.Perm ys) :
    Option.Rel List.Perm (output q xs) (output q ys) := by
  unfold output
  cases q.template with
  | some ts =>
    dsimp only
    rw [templates, templates]
    exact .some (p.flatMap_right _)
  | none =>
    dsimp only
    unfold fromSelect
    cases h : ["s","p","o"].all q.columns.contains
    · exact .none
    · exact map_perm _ p

noncomputable def read (p : PackV4) (tab : Tables) (v : matching_kernel.View)
    (visible : List Triple) (q : Query) := do
  let rows ← Dynamic.evaluate p tab v visible q.patterns q.initial q.columns q.unique
  .ok (output q rows)

def Reads (p : PackV4) (tab : Tables) (input : List Occurrence) (closed : List Quad)
    (v : matching_kernel.View) : Prop :=
  ∀ (prior visible : List Triple), Enumeration prior visible → ∀ q,
    read p tab v visible q ⦃ result =>
      Option.Rel List.Perm result (asset q (snapshotData input closed v prior)) ⦄

private theorem split_reads {a b : Result Bag} {xs : Bag}
    (ok : (do let x ← a
              let y ← b
              .ok (x,y)) ⦃ pair => pair.1.Perm xs ∧ pair.2.Perm xs ∧ pair.1.Perm pair.2 ⦄) :
    (a ⦃ x => x.Perm xs ⦄) ∧ (b ⦃ y => y.Perm xs ⦄) := by
  cases a <;> cases b <;> simp_all

theorem read_both {parse input closed original loaded}
    (delivered : Lifecycle.RoutedAnswers parse input closed original loaded)
    (accepted : matching.PackV4.index_integrity original = .ok .Valid)
    (v : matching_kernel.View) :
    Reads original (tables parse original) input closed v ∧
    Reads loaded (tables parse loaded) input closed v := by
  have pair (visible : List Triple) (q : Query) :=
    split_reads ((delivered.1.1 accepted).2 v visible visible (fun _ => Iff.rfl)
      q.patterns q.initial q.columns q.unique)
  have same {prior visible : List Triple} (e : Enumeration prior visible) (q : Query) :
      (select (bgp (snapshotData input closed v visible) q.patterns q.initial) q.columns q.unique).Perm
        (select (bgp (snapshotData input closed v prior) q.patterns q.initial) q.columns q.unique) := by
    refine answers_perm (d := snapshotData input closed v visible) (e := snapshotData input closed v prior) ?_ (.refl _) _ _ _ _
    have mem (x : Triple) : x ∈ visible ↔ x ∈ prior := ⟨fun h => e.2.2 h, fun h => e.2.1 h⟩
    apply (List.perm_ext_iff_of_nodup (distinct_nodup _) (distinct_nodup _)).mpr
    intro t
    simp [mem]
  constructor
  · intro prior visible e q
    unfold read
    apply Aeneas.Std.WP.spec_bind (pair visible q).1
    intro rows perm
    rw [Aeneas.Std.WP.spec_ok]
    exact output_perm q (perm.trans (same e q))
  · intro prior visible e q
    unfold read
    apply Aeneas.Std.WP.spec_bind (pair visible q).2
    intro rows perm
    rw [Aeneas.Std.WP.spec_ok]
    exact output_perm q (perm.trans (same e q))

end DerivedRead
