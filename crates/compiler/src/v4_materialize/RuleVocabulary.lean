import Std

namespace RuleVocabulary

/-- A rule constant has the canonical dictionary position of its spelling. -/
def idOf (words : List String) (key : String) : Option Nat :=
  words.idxOf? key

/-- Only an incremental build needs a table for remapping the previous snapshot. -/
def translationRows (previous : Bool) (terms : Nat) : Nat :=
  match previous with
  | false => 0
  | true => terms

end RuleVocabulary
