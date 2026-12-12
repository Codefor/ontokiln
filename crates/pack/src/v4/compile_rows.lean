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

end CompileRows
