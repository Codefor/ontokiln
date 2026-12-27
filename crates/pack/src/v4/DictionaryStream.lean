import Std

/-! A checksummed dictionary supplies section bounds and nonempty term
widths. This byte model uses no UTF-8, RDF parser, allocator or digest
assumptions. The same final validations apply after the bytes are decoded. -/
namespace DictionaryStream

def stream {B : Type} (terms : List (List B)) : List B := terms.flatMap id

def read {B : Type} : List Nat → List B → Option (List (List B))
  | [], bytes => if bytes.isEmpty then some [] else none
  | n :: ns, bytes => do
      if n = 0 ∨ bytes.length < n then none
      else
        let rest ← read ns (bytes.drop n)
        return bytes.take n :: rest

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

end DictionaryStream
