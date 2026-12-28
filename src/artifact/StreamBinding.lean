import src.artifact.binding

namespace ManifestBinding.Stream

/-- The manifest describes the retained header followed by the bytes of the
decoding pass. A digest from a separate pass cannot substitute for it. -/
def load {B H M P : Type} [DecidableEq H] [DecidableEq M]
    (hash : List B → H) (parse : List B → Option (P × M))
    (header body : List B) (expected : Descriptor H M) : Option P := do
  let image := header ++ body
  if expected.byteCount ≠ image.length ∨ expected.digest ≠ hash image then none
  else
    let (pack, actual) ← parse body
    if actual = expected.metadata then some pack else none

theorem load_binds {B H M P : Type} [DecidableEq H] [DecidableEq M]
    (hash : List B → H) (parse : List B → Option (P × M))
    (header body : List B) (expected : Descriptor H M) (pack : P) :
    load hash parse header body expected = some pack ↔
      Binds hash (fun image => parse (image.drop header.length)) (header ++ body) expected pack := by
  unfold load Binds
  simp only [List.drop_left, List.length_append]
  by_cases size : expected.byteCount = header.length + body.length
  · by_cases digest : expected.digest = hash (header ++ body)
    · cases parse body with
      | none => simp [size, digest]
      | some pair =>
        rcases pair with ⟨p, m⟩
        by_cases same : m = expected.metadata <;> simp [size, digest, same]
    · simp [size, digest]
  · simp [size]

end ManifestBinding.Stream
