import DecisionRust
import crates.compiler.src.v4_materialize.RuleVocabulary

/-! K38. The projection pins the ascending spelling comparator, checked
conversion and full-build call path. A successful search returns a matching
position in the sorted slice. An unsuccessful search proves absence, by the
standard library search contract. The independent specification searches by
spelling without requiring a sorted input. -/
namespace RuleVocabulary

theorem correct_id (words : List String) (key : String) (located : Option Nat)
    (unique : words.Nodup) (size : words.length < 4294967295)
    (hit : ∀ i, located = some i → words[i]? = some key)
    (miss : located = none → key ∉ words) :
    Captured.ruleTermId located = idOf words key := by
  cases located with
  | none =>
    have absent := List.idxOf?_eq_none_iff.mpr (miss rfl)
    simp [Captured.ruleTermId, idOf, absent]
  | some i =>
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp (hit i rfl)
    have exactId : words.idxOf? key = some i := by
      refine List.idxOf?_eq_some_iff.mpr ⟨inside, same, ?_⟩
      intro j earlier equal
      have equalIndex := unique.eq_of_getElem_eq (by omega) inside (equal.trans same.symm)
      omega
    have fits : i < 4294967296 := by omega
    simp [Captured.ruleTermId, idOf, exactId, fits]

theorem translation_rows (previous : Bool) (words : Nat) :
    Captured.translationRows previous words = translationRows previous words := by
  cases previous <;> rfl

theorem full_build (words : Nat) : Captured.translationRows false words = 0 := rfl

end RuleVocabulary
