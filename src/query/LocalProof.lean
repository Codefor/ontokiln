import DecisionRust
import src.engine.ReadContract
import src.engine.ContractDecisions

namespace CoreV4.AP06

theorem admission (sel ask data raw expanded : Bool) :
    Captured.localRead sel ask data raw expanded =
      ContractDecisions.localRead sel ask data (raw && expanded) := by
  cases sel <;> cases ask <;> cases data <;> cases raw <;> cases expanded <;> decide

theorem operators (fromWord serviceWord qualified : Bool) :
    Captured.rejectToken fromWord serviceWord qualified = true ↔
      (fromWord = true ∨ serviceWord = true) ∧ qualified = false := by
  simp [Captured.rejectToken, Captured.keyword]

/-- On successful integer recognition no machine-width bound is needed. -/
theorem integer_operations (x y : Int) :
    Captured.add x y = x + y ∧ Captured.subtract x y = x - y ∧
    Captured.multiply x y = x * y := by
  exact ⟨rfl,rfl,rfl⟩

theorem counter06 : Captured.rejectToken false true false = true := by decide

open RDF RDF.Algebra

theorem facets (n : Int) :
    Captured.integer n = true ∧
    (Captured.nonNegativeInteger n = true ↔ 0 ≤ n) ∧
    (Captured.positiveInteger n = true ↔ 1 ≤ n) ∧
    (Captured.nonPositiveInteger n = true ↔ n ≤ 0) ∧
    (Captured.negativeInteger n = true ↔ n ≤ -1) := by
  simp [Captured.integer, Captured.nonNegativeInteger, Captured.positiveInteger,
    Captured.nonPositiveInteger, Captured.negativeInteger]
  omega

/-- The serializer sees solutions in iterator order. No successful prefix
is returned if the iterator later fails. -/
def drain : List (Option Row) → Option Bag
  | [] => some []
  | none::_ => none
  | some x::rest => (drain rest).map (x :: ·)

theorem serialize (xs : List (Option Row)) (ys : Bag) :
    drain xs = some ys ↔ xs = ys.map some := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [drain]
  | cons x xs ih => cases x <;> cases ys <;> simp [drain, ih] <;> grind

theorem delivered (seed facts : List Quad) (v : View) (d : Data)
    (plain : d.graph.Perm (data seed facts v []).graph)
    (named : d.named.Perm (data seed facts v []).named)
    (ps : List Pattern) (initial : Bag) (cols : List String) (unique : Bool) :
    let raw := bgp d ps initial
    let expected := bgp (data seed facts v []) ps initial
    (∃ out, drain ((select raw cols unique).map some) = some out ∧
      out.Perm (select expected cols unique)) ∧ ask raw = ask expected := by
  refine ⟨⟨_, (serialize _ _).mpr rfl, answers_perm plain named _ _ _ _⟩, ?_⟩
  have lengths := (answers_perm plain named ps initial [] false).length_eq
  simp only [projection_size] at lengths
  apply Bool.eq_iff_iff.mpr
  simp [ask, ← List.length_eq_zero_iff, lengths]

theorem default_once (seed rows : List Quad) (v : View) (t : Triple) :
    (unionGraph seed rows v).count t = 1 ↔ defaultGraph (dataset seed rows) v t := by
  rw [(union_exact seed rows v).1.count, ← (union_exact seed rows v).2]
  split <;> simp_all

end CoreV4.AP06
