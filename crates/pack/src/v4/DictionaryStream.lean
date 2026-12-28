import Std

/-! A checksummed dictionary supplies section bounds and nonempty term
widths. This byte model uses no UTF-8, RDF parser, allocator or digest
assumptions. The same final validations apply after the bytes are decoded. -/
namespace DictionaryStream

def stream {B : Type} (terms : List (List B)) : List B := terms.flatMap id

/-- Store cumulative byte ends after the leading zero. -/
def ends (start : Nat) : List Nat → List Nat
  | [] => []
  | width :: rest => (start + width) :: ends (start + width) rest

def widths (start : Nat) : List Nat → List Nat
  | [] => []
  | stop :: rest => (stop - start) :: widths stop rest

def read {B : Type} : List Nat → List B → Option (List (List B))
  | [], bytes => if bytes.isEmpty then some [] else none
  | n :: ns, bytes => do
      if n = 0 ∨ bytes.length < n then none
      else
        let rest ← read ns (bytes.drop n)
        return bytes.take n :: rest

theorem widths_ends (start : Nat) (sizes : List Nat) :
    widths start (ends start sizes) = sizes := by
  induction sizes generalizing start with
  | nil => rfl
  | cons size rest ih => simp [widths, ends, ih]

theorem stream_exact {B : Type} (terms : List (List B)) :
    stream terms = terms.flatten := by
  induction terms with
  | nil => rfl
  | cons x xs h => simp [stream, List.flatten_cons] at h ⊢

theorem read_exact {B : Type} (terms : List (List B))
    (nonempty : ∀ term ∈ terms, term ≠ []) :
    read (terms.map List.length) (stream terms) = some terms := by
  rw [stream_exact]
  induction terms with
  | nil => rfl
  | cons term tail ih =>
    have hlen : 0 < term.length := by
      cases term with
      | nil => exact False.elim (nonempty [] (by simp) rfl)
      | cons => simp
    have htail : ∀ t ∈ tail, t ≠ [] := fun t h => nonempty t (by simp [h])
    simp [read, Nat.ne_of_gt hlen, ih htail]

theorem read_saved_offsets {B : Type} (terms : List (List B))
    (nonempty : ∀ term ∈ terms, term ≠ []) :
    read (widths 0 (ends 0 (terms.map List.length))) (stream terms) = some terms := by
  rw [widths_ends, read_exact terms nonempty]

end DictionaryStream

namespace DictionaryStream

/-- The parser stops at the first closing delimiter. For an unescaped
body without an interior delimiter, a borrowed view consumes the same
identifier and quoting it reconstructs the original lexeme. -/
theorem unescapedIriView_exact (iri : List Char) (noClose : '>' ∉ iri) :
    (iri ++ ['>']).takeWhile (· != '>') = iri := by
  induction iri with
  | nil => rfl
  | cons c tail ih =>
    have different : c ≠ '>' := by
      intro same
      subst c
      exact noClose List.mem_cons_self
    have rest : '>' ∉ tail := fun pos => noClose (List.mem_cons_of_mem c pos)
    simp [different, ih rest]

end DictionaryStream
