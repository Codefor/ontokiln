import DecisionRust
import src.engine.ReadContract
import src.engine.ContractDecisions

namespace CoreV4.AP08

theorem reservation (reserved : Option Nat) (s p o : Nat) :
    Captured.allowDerived reserved s p o = ContractDecisions.allowDerived reserved p := by
  rfl

theorem chain_length (count : Nat) : Captured.assetLimit count = false ↔ count > 32 := by
  simp [Captured.assetLimit]

theorem counter08 : Captured.allowDerived (some 2) 1 2 3 = false := by decide

open RDF RDF.Derived

theorem stages (a b c d e f : Nat) (x : a ≤ b) (y : b ≤ c) (z : d ≤ e) (w : e ≤ f) :
    let first := Captured.stageCounts b a e d
    let second := Captured.stageCounts c b f e
    (first.1 + second.1, first.2 + second.2) = Captured.stageCounts c a f d := by
  simp only [Captured.stageCounts, Prod.mk.injEq]
  omega

theorem valid_triple (s p o : Term) :
    Captured.rdfRow (match s with | .resource _ => true | _ => false)
      (match p with | .resource (.iri _) => true | _ => false) =
      (statement (some s) (some p) (some o)).isSome := by
  cases s <;> cases p with
  | literal | triple => rfl
  | resource n => cases n <;> rfl

theorem fresh_scope (a b : String) (i j : Nat) (x y : String)
    (r t : Algebra.Row) (different : a ≠ b) :
    resolve a i r (.fresh x) ≠ resolve b j t (.fresh y) := by
  simp [resolve, different]

def run (seed closed : List Quad) (v : View) (assets : List Asset) (cap : Limits) :=
  if Captured.assetLimit assets.length then
    (steps seed closed v [] assets).bind fun visits =>
      let totals := Captured.stageCounts visits.length 0 (distinct visits).length 0
      if totals.1 ≤ cap.rows && totals.2 ≤ cap.facts then
        some (Algebra.data seed closed v visits)
      else none
  else none

theorem matches_request (seed closed : List Quad) (v : View) (xs : List Asset) (cap : Limits) :
    run seed closed v xs cap = request seed closed v xs cap := by
  simp only [run, request, Captured.assetLimit, Captured.stageCounts, Nat.sub_zero,
    Bool.and_eq_true, decide_eq_true_eq]
  split <;> rename_i len
  · rw [ite_eq_right (show ¬xs.length > 32 by omega)]
    cases steps seed closed v [] xs <;> simp <;> grind
  · rw [ite_eq_left (show xs.length > 32 by omega)]

theorem isolated (seed closed : List Quad) (v : View) (xs : List Asset) (cap : Limits)
    (result : Algebra.Data) (ok : run seed closed v xs cap = some result) :
    result.named = (Algebra.data seed closed v []).named := by
  rw [matches_request] at ok
  exact (isolation _ _ _ _ _ _ ok).1

end CoreV4.AP08
