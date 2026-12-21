import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP02

theorem admission (key : String) (used : List String) :
    Captured.document key used = ContractDecisions.validDocument key used := by
  simp [Captured.document, ContractDecisions.validDocument]

theorem position (offset index : Nat) : Captured.slot offset index = offset + index := by rfl

/- The input S includes every field and the frozen content. P is the
entire parsed document, including graph and blank-node identity. An invalid
identifier is distinguished from every error returned by the parser. -/
section
variable {S P E : Type} (parse : Nat → S → Except E P)

def validPrefix {S : Type} (seen : List String) : List (String × S) → List (String × S)
  | [] => []
  | (key, src) :: rest =>
    if Captured.document key seen then (key, src) :: validPrefix (seen ++ [key]) rest else []

def collectDocs (offset index : Nat) (done : List (String × P)) :
    List (String × S) → Except (Option E) (List (String × P))
  | [] => .ok done
  | (key, src) :: rest =>
    match parse (Captured.slot offset index) src with
    | .error e => .error (some e)
    | .ok val => collectDocs offset (index+1) (done ++ [(key,val)]) rest

def batch (done : List (String × P)) (src : List (String × S)) :
    Except (Option E) (List (String × P)) :=
  let valid := validPrefix (done.map Prod.fst) src
  match collectDocs parse done.length 0 done valid with
  | .error e => .error e
  | .ok values => if valid.length = src.length then .ok values else .error none

def serial (done : List (String × P)) :
    List (String × S) → Except (Option E) (List (String × P))
  | [] => .ok done
  | (key, src) :: rest =>
    if ContractDecisions.validDocument key (done.map Prod.fst) then
      match parse done.length src with
      | .error err => .error (some err)
      | .ok val => serial (done ++ [(key,val)]) rest
    else .error none

private theorem slide (done : List (String × P)) (xs : List (String × S))
    (off i off' j : Nat) (same : off + i = off' + j) :
    collectDocs parse off i done xs = collectDocs parse off' j done xs := by
  induction xs generalizing i j done with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨k,s⟩ := a
    simp only [collectDocs, position, same]
    cases parse (off' + j) s with
    | error => rfl
    | ok v => exact ih _ _ _ (by omega)

/-- Indexed parallel collection and the single-document fast path agree
with serial admission. A parse failure preceding a duplicate wins. -/
theorem ordered (done : List (String × P)) (xs : List (String × S)) :
    batch parse done xs = serial parse done xs := by
  induction xs generalizing done with
  | nil => simp [batch, validPrefix, collectDocs, serial]
  | cons a rest ih =>
    obtain ⟨k,s⟩ := a
    simp only [batch, validPrefix, admission, serial]
    by_cases hd : ContractDecisions.validDocument k (done.map Prod.fst) = true <;> simp only [hd, ↓reduceIte]
    · simp only [collectDocs, position, Nat.add_zero]
      cases parse done.length s with
      | error => rfl
      | ok v =>
        simp only [Nat.zero_add]
        rw [slide parse (done ++ [(k,v)]) _ done.length 1 (done ++ [(k,v)]).length 0 (by simp)]
        rw [← ih]
        simp [batch]
    · simp [collectDocs]

/-- For a non-empty preparation within the document-ID bound, any common
downstream compilation sees the same error or the same ordered input. -/
theorem append (done : List (String × P)) (first extra : List (String × S)) :
    batch parse done (first ++ extra) =
    (match batch parse done first with
    | .error err => .error err
    | .ok saved => batch parse saved extra) := by
  simp only [ordered]
  induction first generalizing done with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨k,s⟩ := a
    simp only [List.cons_append, serial]
    by_cases hd : ContractDecisions.validDocument k (done.map Prod.fst) = true <;> simp only [hd, ↓reduceIte]
    · cases parse done.length s with
      | error => rfl
      | ok val => exact ih _
    · rfl
/-- The same observable output includes any downstream build error. The
parser may fail arbitrarily, so this also covers an empty or invalid suffix. -/
theorem prepared {A : Type} (finish : Except (Option E) (List (String × P)) → A)
    (first extra : List (String × S)) (saved : List (String × P))
    (frozen : batch parse [] first = .ok saved) :
    finish (batch parse saved extra) = finish (batch parse [] (first ++ extra)) := by
  rw [append, frozen]
end

theorem counter02 : Captured.document "d" ["d"] = false := by decide

end CoreV4.AP02
