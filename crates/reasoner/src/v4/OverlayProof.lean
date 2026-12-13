import Lean.Util.CollectAxioms
import Lean.Elab.Command
import DatasetRust
import crates.reasoner.src.v4.dataset_route

open Aeneas Aeneas.Std ontokiln_reasoner.v4
open scoped Aeneas

namespace DatasetRoute.Overlay

variable {T E D S : Type} {api : overlay.Terms D T E} {rows : overlay.Rows S T}
    {dict : D} {key : T → Option U32}

abbrev Code := overlay.Encoded
abbrev Triple (T : Type) := Array T 3#usize
abbrev Row (T : Type) := Triple (Code T)

structure TermLaw (dict : D) (key : T → Option U32) : Prop where
  lookup : ∀ term, api.lookup dict term ⦃ r => r = key term ⦄
  copy : ∀ term, api.copy term ⦃ r => r = term ⦄
  read : ∀ term k, key term = some k → api.read dict k ⦃ r => r = .Ok term ⦄

def encode (key : T → Option U32) (term : T) : Code T :=
  match key term with
  | some k => .Stored k
  | none => .External term

theorem internalize_correct (law : TermLaw (api := api) dict key) (term : T) :
    overlay.internalize api dict term ⦃ r => r = encode key term ⦄ := by
  unfold overlay.internalize
  apply Aeneas.Std.WP.spec_bind (law.lookup term)
  intro found h
  rw [h]
  unfold encode
  cases key term with
  | some => simp
  | none =>
    apply Aeneas.Std.WP.spec_bind (law.copy term)
    intro duplicate he
    simp [he]

theorem round_trip (law : TermLaw (api := api) dict key) (term : T) :
    (do let c ← overlay.internalize api dict term
        overlay.externalize api dict c) ⦃ r => r = .Ok term ⦄ := by
  apply Aeneas.Std.WP.spec_bind (internalize_correct law term)
  intro c h
  rw [h]
  unfold encode
  cases hk : key term with
  | none => simp [overlay.externalize]
  | some id => exact law.read term id hk

theorem stored_read (dict : D) (id : U32) :
    overlay.externalize api dict (.Stored id) = api.read dict id := rfl

def col (r : Triple T) (i : Fin 3) := r.val[i.val]'(by simp)

private theorem read0 (r : Triple T) : overlay.at (Array.to_slice r) 0#usize = .ok (col r 0) := by
  simp [overlay.at, Slice.index_usize, col]
private theorem read1 (r : Triple T) : overlay.at (Array.to_slice r) 1#usize = .ok (col r 1) := by
  simp [overlay.at, Slice.index_usize, col]
private theorem read2 (r : Triple T) : overlay.at (Array.to_slice r) 2#usize = .ok (col r 2) := by
  simp [overlay.at, Slice.index_usize, col]

def mapRow {A B : Type} (f : A → B) (row : Triple A) : Triple B :=
  Array.make 3#usize [f (col row 0), f (col row 1), f (col row 2)]

structure SetLaw (member : S → Row T → Prop) : Prop where
  empty : rows.empty ⦃ s => ∀ x, ¬ member s x ⦄
  insert : ∀ s x, rows.add s x ⦃ next => ∀ y, member next y ↔ member s y ∨ y = x ⦄
  contains : ∀ s x, rows.contains_row s x ⦃ yes => yes = true ↔ member s x ⦄

variable {member : S → Row T → Prop}

private theorem build_loop_correct (terms : TermLaw (api := api) dict key)
    (set : SetLaw (rows := rows) member) (xs : Slice (Triple T)) (s : S) (i : Usize) :
    overlay.build_loop api rows dict xs s i ⦃ r => ∀ y,
      member r y ↔ member s y ∨ y ∈ (xs.val.drop i.val).map (mapRow (encode key)) ⦄ := by
  rw [overlay.build_loop.eq_def]
  dsimp only
  split
  · have fits : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec xs i fits)
    intro x hx
    simp only [← hx, lift, Aeneas.Std.bind_ok, read0, read1, read2]
    apply Aeneas.Std.WP.spec_bind (internalize_correct terms (col x 0))
    intro a ha
    apply Aeneas.Std.WP.spec_bind (internalize_correct terms (col x 1))
    intro b hb
    apply Aeneas.Std.WP.spec_bind (internalize_correct terms (col x 2))
    intro c hc
    rw [ha, hb, hc]
    apply Aeneas.Std.WP.spec_bind (set.insert s (mapRow (encode key) x))
    intro next h
    step as ⟨j, advanced⟩
    apply Aeneas.Std.WP.spec_mono (build_loop_correct terms set xs next j)
    intro result valid y
    rw [valid, advanced, h]
    simp only [List.map_cons, List.mem_cons, or_assoc]
  · have past : xs.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem build_correct (terms : TermLaw (api := api) dict key)
    (set : SetLaw (rows := rows) member) (xs : Slice (Triple T)) :
    overlay.build api rows dict xs ⦃ r => ∀ y,
      member r y ↔ y ∈ xs.val.map (mapRow (encode key)) ⦄ := by
  unfold overlay.build
  apply Aeneas.Std.WP.spec_bind set.empty
  intro s empty
  apply Aeneas.Std.WP.spec_mono (build_loop_correct terms set xs s 0#usize)
  intro result h y
  simpa [empty] using h y

variable {eq : overlay.Equal T}

def EqualLaw (eq : overlay.Equal T) : Prop :=
  ∀ x y, eq.same x y ⦃ yes => yes = true ↔ x = y ⦄

def Fits (bound : Option (Code T)) (actual : Code T) :=
  bound = none ∨ bound = some actual

def Matches (pattern : Triple (Option (Code T))) (row : Row T) :=
  Fits (col pattern 0) (col row 0) ∧ Fits (col pattern 1) (col row 1) ∧
    Fits (col pattern 2) (col row 2)

private theorem agrees_correct (law : EqualLaw eq) (x : Option (Code T)) (y : Code T) :
    overlay.agrees eq x y ⦃ yes => yes = true ↔ Fits x y ⦄ := by
  rcases x with _ | (_ | a) <;> cases y <;> simp [overlay.agrees, Fits]
  exact law _ _

theorem matches_correct (law : EqualLaw eq) (pattern : Triple (Option (Code T))) (row : Row T) :
    overlay.matches eq pattern row ⦃ yes => yes = true ↔ Matches pattern row ⦄ := by
  unfold overlay.matches Matches
  simp only [lift, Aeneas.Std.bind_ok, read0, read1, read2]
  apply Aeneas.Std.WP.spec_bind (agrees_correct law _ _)
  intro first hf
  cases first with
  | false => simp [← hf]
  | true =>
    simp only [ite_true, hf.mp rfl, true_and]
    apply Aeneas.Std.WP.spec_bind (agrees_correct law _ _)
    intro second hs
    cases second with
    | false => simp [← hs]
    | true =>
      simp only [ite_true, hs.mp rfl, true_and]
      exact agrees_correct law _ _

def stored (T : Type) (x : Triple U32) : Row T := mapRow overlay.Encoded.Stored x

open Classical in
theorem base_correct (set : SetLaw (rows := rows) member) (s : S) (x : Triple U32) :
    overlay.base rows s x ⦃ r =>
      r = if member s (stored T x) then none else some (stored T x) ⦄ := by
  unfold overlay.base
  simp only [lift, Aeneas.Std.bind_ok, read0, read1, read2]
  apply Aeneas.Std.WP.spec_bind (set.contains s (stored T x))
  intro b h
  simp only [← h]
  cases b <;> simp [stored, mapRow]

/-- Standard iterator semantics of filter_map, filter and chain. Only the
    production callbacks decide which rows survive. -/
def filterBase (rows : overlay.Rows S T) (s : S) : List (Triple U32) → Result (List (Row T))
  | [] => .ok []
  | x :: xs => do
    let row ← overlay.base rows s x
    let rest ← filterBase rows s xs
    .ok (row.toList ++ rest)

def filterAdded (eq : overlay.Equal T) (pattern : Triple (Option (Code T))) :
    List (Row T) → Result (List (Row T))
  | [] => .ok []
  | x :: xs => do
    let yes ← overlay.matches eq pattern x
    let rest ← filterAdded eq pattern xs
    .ok (if yes then x :: rest else rest)

open Classical in
private theorem base_list (set : SetLaw (rows := rows) member) (s : S) (xs : List (Triple U32)) :
    filterBase rows s xs ⦃ r =>
      r = (xs.map (stored T)).filter (fun x => decide (¬ member s x)) ⦄ := by
  induction xs with
  | nil => simp [filterBase]
  | cons x xs ih =>
    rw [filterBase]
    apply Aeneas.Std.WP.spec_bind (base_correct set s x)
    intro row hr
    apply Aeneas.Std.WP.spec_bind ih
    intro rest hrest
    by_cases present : member s (stored T x) <;> simp [hr, hrest, present]

open Classical in
private theorem added_list (law : EqualLaw eq) (pattern : Triple (Option (Code T)))
    (xs : List (Row T)) :
    filterAdded eq pattern xs ⦃ r => r = xs.filter (fun x => decide (Matches pattern x)) ⦄ := by
  induction xs with
  | nil => simp [filterAdded]
  | cons x xs ih =>
    rw [filterAdded]
    apply Aeneas.Std.WP.spec_bind (matches_correct law pattern x)
    intro b hb
    apply Aeneas.Std.WP.spec_bind ih
    intro rest hrest
    cases b <;> simp [← hb, hrest]

theorem merge_correct (set : SetLaw (rows := rows) member) (law : EqualLaw eq) (s : S)
    (pattern : Triple (Option (Code T))) (base : List (Triple U32)) (added : List (Row T))
    (unionDistinct : (base.map (stored T)).Nodup)
    (unionMatches : ∀ x ∈ base.map (stored T), Matches pattern x)
    (setDistinct : added.Nodup) (enumerates : ∀ x, member s x ↔ x ∈ added) :
    (do let b ← filterBase rows s base
        let a ← filterAdded eq pattern added
        Result.ok (b ++ a)) ⦃ r => Merged (base.map (stored T)) added (Matches pattern) r ⦄ := by
  classical
  apply Aeneas.Std.WP.spec_bind (base_list set s base)
  intro b hb
  apply Aeneas.Std.WP.spec_bind (added_list law pattern added)
  intro a ha
  rw [Aeneas.Std.WP.spec_ok, hb, ha]
  simpa only [decide_eq_true_eq] using merge_exact (base.map (stored T)) added
    (fun x => decide (¬ member s x)) (fun x => decide (Matches pattern x))
    unionDistinct setDistinct (by simpa using unionMatches) (by simp [enumerates])

open Lean in
run_cmd do
  for n in [``internalize_correct, ``round_trip, ``stored_read, ``build_correct, ``merge_correct] do
    for dep in ← Lean.collectAxioms n do
      unless dep ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {dep}"

end DatasetRoute.Overlay
