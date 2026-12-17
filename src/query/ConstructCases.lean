import src.query.Construct

namespace RDF.FreshCases
open Fresh

private def exchange : Nat → Nat
  | 1 => 10
  | 10 => 1
  | i => i

theorem rename_scope :
    relabel exchange (name 1 "k:part") = "10:k:part" ∧
    relabel exchange (name 10 "k:part") = "1:k:part" ∧
    relabel exchange "01:k" = "01:k" ∧
    relabel exchange "x" = "x" ∧
    resource "A" exchange (.blank "B" (name 1 "k")) = .blank "B" "1:k" ∧
    term "A" exchange (.triple (.blank "input" (name 1 "k")) "p" (.resource (.blank "A" (name 10 "x")))) =
      .triple (.blank "input" "1:k") "p" (.resource (.blank "A" "1:x")) := by
  have digits : "01".toNat? = some 1 := by
    have valid : "01".isNat = true := by
      apply String.isNat_of_isDigit (by decide)
      simp
    rw [String.toNat?_eq_some_ofDigitChars valid]
    decide +kernel
  have zero : splitName "01:k" = some (1,"k") := by
    simp [splitName, digits]
  have bad : splitName "x" = none := by simp [splitName]
  simp [resource, term, relabel, split_name, zero, bad, exchange]
  decide +kernel

end RDF.FreshCases
