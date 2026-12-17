import Std

/-! Sorted physical quads form runs. Within one run, assertion wins and
    the documents are a set. Distinct graph IDs are distinct keys. -/
namespace CompileRows

structure Row (Q D : Type) where
  quad : Q
  asserted : Bool
  docs : List D

variable {Q D : Type}

def combine (a b : Row Q D) : Row Q D :=
  ⟨a.quad, a.asserted || b.asserted, a.docs ++ b.docs⟩

def merge [DecidableEq Q] (pending : Option (Row Q D)) : List (Row Q D) → List (Row Q D)
  | [] => pending.toList
  | x :: xs =>
    match pending with
    | none => merge (some x) xs
    | some p => if p.quad = x.quad then merge (some (combine p x)) xs
      else p :: merge (some x) xs

theorem exact_union [DecidableEq Q] (P : Row Q D → Prop)
    (union : ∀ a b, a.quad = b.quad → (P (combine a b) ↔ P a ∨ P b))
    (p : Option (Row Q D)) (xs : List (Row Q D)) :
    (∃ r ∈ merge p xs, P r) ↔ ∃ r ∈ p.toList ++ xs, P r := by
  induction xs generalizing p with
  | nil => simp [merge]
  | cons x xs ih =>
    cases p with
    | none => simpa [merge] using ih (some x)
    | some a =>
      by_cases eq : a.quad = x.quad
      · simp [merge, eq, ih, union a x eq, or_assoc]
      · simp [merge, eq, ih]

theorem assertions [DecidableEq Q] (xs : List (Row Q D)) (q : Q) :
    (∃ r ∈ merge none xs, r.quad = q ∧ r.asserted = true) ↔
    ∃ r ∈ xs, r.quad = q ∧ r.asserted = true := by
  simpa using exact_union (fun r => r.quad = q ∧ r.asserted = true)
    (by intro a b eq; simp [combine, eq, and_or_left]) none xs

theorem documents [DecidableEq Q] (xs : List (Row Q D)) (q : Q) (doc : D) :
    (∃ r ∈ merge none xs, r.quad = q ∧ doc ∈ r.docs) ↔
    ∃ r ∈ xs, r.quad = q ∧ doc ∈ r.docs := by
  simpa using exact_union (fun r => r.quad = q ∧ doc ∈ r.docs)
    (by intro a b eq; simp [combine, eq, and_or_left]) none xs

structure Columns (Q D : Type) where
  quads : List Q
  flags : List Bool
  offsets : List Nat
  ids : List D

def emit (canonical : List D → List D) (c : Columns Q D) (r : Row Q D) :=
  let ids := c.ids ++ canonical r.docs
  Columns.mk (c.quads ++ [r.quad]) (c.flags ++ [r.asserted]) (c.offsets ++ [ids.length]) ids

def empty : Columns Q D := ⟨[], [], [0], []⟩

theorem layout (canonical : List D → List D) (c : Columns Q D) (xs : List (Row Q D)) :
    let out := xs.foldl (emit canonical) c
    out.quads = c.quads ++ xs.map Row.quad ∧ out.flags = c.flags ++ xs.map Row.asserted ∧
    out.ids = c.ids ++ xs.flatMap (fun r => canonical r.docs) ∧
    out.offsets = c.offsets ++ ((xs.map (fun r => (canonical r.docs).length)).scanl
      (· + ·) c.ids.length).tail := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases xs with
    | nil => simp [emit]
    | cons => simpa [emit] using ih (emit canonical c x)

/-- Physical source lookups use two consecutive offsets. A malformed range
is distinguishable from a successful lookup of an empty inferred slice. -/
def rangeAt (offsets : List Nat) (ids : List D) (i : Nat) : Option (List D) := do
  let lo ← offsets[i]?
  let hi ← offsets[i+1]?
  if lo ≤ hi ∧ hi ≤ ids.length then some ((ids.drop lo).take (hi-lo)) else none

/-- Read every stored interval in physical row order. Missing bounds
are distinct from an empty interval, including on the final row. -/
def intervals (offsets : List Nat) (ids : List D) (count : Nat) : Option (List (List D)) :=
  (List.range count).mapM (rangeAt offsets ids)

private theorem runs [DecidableEq Q] (le : Q → Q → Prop)
    (anti : ∀ a b, le a b → le b a → a = b) (p : Row Q D) (xs : List (Row Q D))
    (order : (p.quad :: xs.map Row.quad).Pairwise le) :
    ((merge (some p) xs).map Row.quad).Nodup := by
  induction xs generalizing p with
  | nil => simp [merge]
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    by_cases eq : p.quad = x.quad
    · rw [merge, ite_eq_left eq]
      apply ih
      simpa only [combine, eq, List.map_cons] using rest
    · rw [merge, ite_eq_right eq, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih x rest⟩
      rw [List.mem_map, exact_union (fun r : Row Q D => r.quad = p.quad)
        (by intro a b same; simp [combine, same])]
      intro found
      have prev := first x.quad (by simp)
      have later := (List.pairwise_cons.mp rest).1
      simp only [Option.toList_some, List.singleton_append, List.mem_cons] at found
      obtain ⟨r, hr, same⟩ := found
      rcases hr with rfl | hr
      · exact eq same.symm
      · exact eq (anti _ _ prev (later _ (List.mem_map.mpr ⟨r, hr, same⟩)))

theorem unique_keys [DecidableEq Q] (le : Q → Q → Prop)
    (anti : ∀ a b, le a b → le b a → a = b) (xs : List (Row Q D))
    (order : (xs.map Row.quad).Pairwise le) :
    ((merge none xs).map Row.quad).Nodup := by
  cases xs with
  | nil => simp [merge]
  | cons x xs => exact runs le anti x xs order

private theorem slice_aux (canonical : List D → List D) (xs : List (Row Q D))
    (c : Columns Q D) (prior : List Nat) (h : c.offsets = prior ++ [c.ids.length])
    (i : Nat) (r : Row Q D) (atRow : xs[i]? = some r) :
    let out := xs.foldl (emit canonical) c
    rangeAt out.offsets out.ids (prior.length+i) = some (canonical r.docs) := by
  induction xs generalizing i c prior with
  | nil => simp at atRow
  | cons x xs ih =>
    cases i with
    | succ i =>
      have step := ih (emit canonical c x) c.offsets rfl i atRow
      rw [show c.offsets.length + i = prior.length + (i+1) by simp [h]; omega] at step
      exact step
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atRow
      subst r
      have cols := (layout canonical (emit canonical c x) xs).2.2
      rw [List.foldl_cons]
      dsimp only
      rw [cols.1, cols.2]
      simp [rangeAt, emit, h, List.append_assoc]

theorem source_slice (canonical : List D → List D) (xs : List (Row Q D))
    (i : Nat) (r : Row Q D) (atRow : xs[i]? = some r) :
    let out := xs.foldl (emit canonical) empty
    rangeAt out.offsets out.ids i = some (canonical r.docs) := by
  simpa using slice_aux canonical xs empty [] rfl i r atRow

end CompileRows
