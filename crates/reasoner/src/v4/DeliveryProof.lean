import Lean.Util.CollectAxioms
import Lean.Elab.Command
import DatasetRust
import crates.reasoner.src.v4.dataset_route

open Aeneas Aeneas.Std ontokiln_reasoner.v4
open scoped Aeneas

namespace DatasetRoute.Delivery

variable {T S : Type} {api : delivery.Names S} {has : S → U32 → Prop}

def NameLaw (has : S → U32 → Prop) : Prop :=
  ∀ s id, api.insert_graph s id ⦃ next => ∀ g, has next g ↔ has s g ∨ g = id ⦄

/-- Interpret the standard Pack iterator by its stream of graph IDs and
    assertion flags. This order need not be sorted or duplicate-free. -/
def catalog (api : delivery.Names S) (d : U32) (a b : S) :
    List (U32 × Bool) → Result (S × S)
  | [] => .ok (a, b)
  | (g, flag) :: xs => do
    let (a', b') ← delivery.register api a b g flag d
    catalog api d a' b' xs

private theorem register_correct (law : NameLaw (api := api) has) (d : U32) (a b : S)
    (g : U32) (flag : Bool) :
    delivery.register api a b g flag d ⦃ r => ∀ k,
      (has r.1 k ↔ has a k ∨ (k ≠ d ∧ k = g ∧ flag = true)) ∧
      (has r.2 k ↔ has b k ∨ (k ≠ d ∧ k = g ∧ flag = false)) ⦄ := by
  unfold delivery.register
  by_cases same : g = d
  · subst g
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok]
    intro k
    grind
  · simp only [bne_iff_ne, ite_eq_left same]
    cases flag with
    | true =>
      simp only [ite_true]
      apply Aeneas.Std.WP.spec_bind (law a g)
      intro x hx
      rw [Aeneas.Std.WP.spec_ok]
      intro k
      simp [hx]
      grind
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply Aeneas.Std.WP.spec_bind (law b g)
      intro x hx
      rw [Aeneas.Std.WP.spec_ok]
      intro k
      simp [hx]
      grind

theorem catalog_correct (law : NameLaw (api := api) has) (d : U32) (a b : S)
    (xs : List (U32 × Bool)) :
    catalog api d a b xs ⦃ r => ∀ k,
      (has r.1 k ↔ has a k ∨ Listed xs d k (some true)) ∧
      (has r.2 k ↔ has b k ∨ Listed xs d k (some false)) ⦄ := by
  induction xs generalizing a b with
  | nil => simp [catalog, Listed]
  | cons head tail ih =>
    obtain ⟨g, flag⟩ := head
    rw [catalog]
    apply Aeneas.Std.WP.spec_bind (register_correct law d a b g flag)
    rintro ⟨x, y⟩ h
    apply Aeneas.Std.WP.spec_mono (ih x y)
    intro result ht k
    specialize h k
    dsimp only at h
    simp only [(ht k).1, (ht k).2, h.1, h.2]
    simp [Listed]
    grind

private theorem listed_loop (xs : Slice U32) (g : U32) (i : Usize) :
    delivery.listed_loop xs g i ⦃ yes => yes = true ↔ g ∈ xs.val.drop i.val ⦄ := by
  rw [delivery.listed_loop.eq_def]
  dsimp only
  split
  · have fits : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec xs i fits)
    intro x hx
    rw [← hx]
    split
    · rename_i eq
      simp [eq]
    · rename_i ne
      step as ⟨j, advanced⟩
      apply Aeneas.Std.WP.spec_mono (listed_loop xs g j)
      intro r h
      simpa [advanced, Ne.symm ne] using h
  · have past : xs.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem listed_correct (xs : Slice U32) (g : overlay.Encoded T) :
    delivery.listed xs g ⦃ yes => yes = true ↔ ∃ id ∈ xs.val, g = .Stored id ⦄ := by
  cases g with
  | External t => simp [delivery.listed]
  | Stored id => simpa [delivery.listed] using listed_loop xs id 0#usize

def physical : Option (overlay.Encoded T) → Option (Option U32)
  | none => some none
  | some (.Stored id) => some (some id)
  | some (.External _) => none

private theorem bound_correct (t : Option (overlay.Encoded T)) :
    delivery.bound t = .ok (physical t) := by rcases t with _ | (_ | _) <;> rfl

def selection (names : List U32) (graph : Option (Option (overlay.Encoded T)))
    (keys : Option (Array (Option U32) 3#usize)) : delivery.Scan :=
  match graph, keys with
  | some none, none => .Added
  | some none, some p => .Union p
  | none, some p => .Named p none
  | some (some (.Stored g)), some p => if g ∈ names then .Named p (some g) else .Empty
  | _, _ => .Empty

def constraints (s p o : Option (Option U32)) : Option (Array (Option U32) 3#usize) :=
  match s, p, o with
  | some a, some b, some c => some (Array.make 3#usize [a, b, c])
  | _, _, _ => none

set_option maxHeartbeats 800000 in
theorem plan_correct (names : Slice U32) (s p o : Option (overlay.Encoded T))
    (g : Option (Option (overlay.Encoded T))) :
    delivery.plan names s p o g ⦃ result =>
      result = selection names.val g (constraints (physical s) (physical p) (physical o)) ⦄ := by
  unfold delivery.plan
  simp only [bound_correct, Aeneas.Std.bind_ok]
  cases physical s <;> cases physical p <;> cases physical o <;>
    rcases g with _ | (_ | (_ | _)) <;>
    simp [constraints, selection, delivery.scope, dataset_route.route]
  apply Aeneas.Std.WP.spec_bind (listed_correct _ _)
  intro b h
  cases b <;> simp at h <;> simp [h]

def field (q : Array U32 4#usize) (i : Fin 4) := q.val[i.val]'(by simp)

theorem project_correct (T : Type) (q : Array U32 4#usize) (d : U32) :
    delivery.project T q d ⦃ row =>
      if field q 0 = d then row = none else
        row = some (Array.make 3#usize [.Stored (field q 1), .Stored (field q 2),
          .Stored (field q 3)], .Stored (field q 0)) ⦄ := by
  simp [delivery.project, field, Slice.index_usize, lift]
  split <;> simp

abbrev View := ontokiln_reasoner.ontokiln_pack.v4.matching_kernel.View
abbrev Keys := Array (Option U32) 3#usize

def origin : View → Option Bool
  | .Asserted => some true
  | .Inferred => some false
  | .Closure => none

theorem names_for_correct (view : View) (a b c : Slice U32) (xs : List (U32 × Bool)) (d : U32)
    (ha : ∀ k, k ∈ a.val ↔ Listed xs d k (some true))
    (hb : ∀ k, k ∈ b.val ↔ Listed xs d k (some false))
    (hc : ∀ k, k ∈ c.val ↔ k ∈ a.val ∨ k ∈ b.val) :
    delivery.names_for view a b c ⦃ result =>
      ∀ k, k ∈ result.val ↔ Listed xs d k (origin view) ⦄ := by
  cases view with
  | Asserted => simpa [delivery.names_for, origin] using ha
  | Inferred => simpa [delivery.names_for, origin] using hb
  | Closure => simp [delivery.names_for, origin, hc, ha, hb, catalog_union]

/-- A reader interprets the iterator primitives as lists. The default reader
    has already filtered out rows in the overlay. The named reader maps physical
    quads with project. Dispatch chooses their inputs, view and graph restriction. -/
structure StreamLaw {D A R V : Type} (api : delivery.Streams D A R) (read : R → List V)
    (added : A → List V) (base : D → Keys → View → List V)
    (named : D → Keys → Option U32 → View → List V) : Prop where
  empty : api.empty ⦃ r => read r = [] ⦄
  extra : ∀ a, api.added a ⦃ r => read r = added a ⦄
  combined : ∀ d k v a, api.union d k v a ⦃ r => read r = base d k v ++ added a ⦄
  graphs : ∀ d k g v, api.named d k g v ⦃ r => read r = named d k g v ⦄

theorem deliver_correct {D A R V : Type} {streams : delivery.Streams D A R}
    {read : R → List V} {added : A → List V} {base : D → Keys → View → List V}
    {named : D → Keys → Option U32 → View → List V}
    (law : StreamLaw streams read added base named)
    (dataset : D) (view : View) (extra : A) (names : Slice U32)
    (s p o : Option (overlay.Encoded T)) (g : Option (Option (overlay.Encoded T))) :
    (do let scan ← delivery.plan names s p o g
        delivery.dispatch streams dataset scan view extra) ⦃ r =>
      read r = match selection names.val g (constraints (physical s) (physical p) (physical o)) with
      | .Empty => []
      | .Added => added extra
      | .Union k => base dataset k view ++ added extra
      | .Named k id => named dataset k id view ⦄ := by
  apply Aeneas.Std.WP.spec_bind (plan_correct names s p o g)
  intro scan h
  rw [← h]
  cases scan with
  | Empty => exact law.empty
  | Added => exact law.extra _
  | Union k => exact law.combined _ _ _ _
  | Named k id => exact law.graphs _ _ _ _

open Lean in
run_cmd do
  for n in [``deliver_correct, ``names_for_correct, ``catalog_correct, ``catalog_union, ``listed_correct, ``plan_correct, ``project_correct] do
    for dep in ← Lean.collectAxioms n do
      unless dep ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {dep}"

end DatasetRoute.Delivery
