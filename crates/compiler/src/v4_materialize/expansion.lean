import Std

/-! Rule constants extend the sorted canonical spelling table. A term's
destination is its position in the result, independent of the merge order. -/
namespace Expansion

abbrev Tagged (Tag : Type) := String × Tag

def rank (words : List String) (word : String) := words.idxOf word

def Exact {Tag : Type} (old extra result : List (Tagged Tag)) (mapping : List Nat) : Prop :=
  result.Perm (old ++ extra) ∧ (result.map Prod.fst).Pairwise (· < ·) ∧
  mapping = old.map (fun pair => rank (result.map Prod.fst) pair.1)

end Expansion
