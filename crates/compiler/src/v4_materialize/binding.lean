/-! Specification of one rule atom against one physical quad.
An extension must respect all fixed coordinates, keep prior bindings, and
introduce no variables that do not occur in the atom. The four coordinates
include graph position. -/

namespace RuleBinding

inductive Cell (V T : Type) where
  | fixed (term : T)
  | var (name : V)

abbrev Env (V T : Type) := V → Option T

def Covers {V T : Type} (env : Env V T) (coordinate : Cell V T × T) : Prop :=
  match coordinate.1 with
  | .fixed term => term = coordinate.2
  | .var name => env name = some coordinate.2

def Extends {V T : Type} (initial final : Env V T) : Prop :=
  ∀ v t, initial v = some t → final v = some t

def Exact {V T : Type} (initial final : Env V T) (coords : List (Cell V T × T)) : Prop :=
  Extends initial final ∧
  (∀ c ∈ coords, Covers final c) ∧
  (∀ v t, final v = some t → initial v = some t ∨ (Cell.var v, t) ∈ coords)

theorem exact_unique {V T : Type} {a b c : Env V T} {coords : List (Cell V T × T)}
    (ab : Exact a b coords) (ac : Exact a c coords) : b = c := by
  funext v
  have forward : ∀ t, b v = some t → c v = some t := by
    intro t h
    rcases ab.2.2 v t h with known | seen
    · exact ac.1 v t known
    · exact ac.2.1 _ seen
  have backward : ∀ t, c v = some t → b v = some t := by
    intro t h
    rcases ac.2.2 v t h with known | seen
    · exact ab.1 v t known
    · exact ab.2.1 _ seen
  cases hb : b v with
  | none =>
    cases hc : c v with
    | none => rfl
    | some t => exact False.elim (by simpa [hb] using backward t hc)
  | some t => exact (forward t hb).symm

theorem exact_append {V T : Type} {initial middle final : Env V T}
    {prior suffix : List (Cell V T × T)}
    (left : Exact initial middle prior) (right : Exact middle final suffix) :
    Exact initial final (prior ++ suffix) := by
  refine ⟨fun v t h => right.1 v t (left.1 v t h), ?_, ?_⟩
  · intro c present
    rcases List.mem_append.mp present with h | h
    · have covered := left.2.1 c h
      rcases c with ⟨_ | v, term⟩
      · exact covered
      · exact right.1 v term covered
    · exact right.2.1 c h
  · intro v t bound
    rcases right.2.2 v t bound with h | h
    · rcases left.2.2 v t h with initial | prior
      · exact .inl initial
      · exact .inr (List.mem_append_left _ prior)
    · exact .inr (List.mem_append_right _ h)

/-- A joint solution can be factored at any atom boundary without leaking
suffix-only bindings into the prefix environment. Together with
`exact_append`, this is the logical contract for incremental joins. -/
theorem exact_split {V T : Type} {initial final : Env V T}
    {first rest : List (Cell V T × T)} :
    Exact initial final (first ++ rest) ↔
      ∃ middle, Exact initial middle first ∧ Exact middle final rest := by
  classical
  constructor
  · intro joint
    let used (v : V) := ∃ t, initial v = some t ∨ (Cell.var v, t) ∈ first
    let middle : Env V T := fun v => if used v then final v else none
    have agrees (v : V) (known : used v) : middle v = final v := by simp [middle, known]
    have agreesAt (v : V) (t : T) (present : middle v = some t) : final v = some t := by
      by_cases known : used v
      · exact (agrees v known).symm.trans present
      · simp [middle, known] at present
    refine ⟨middle, ⟨?_, ?_, ?_⟩, ⟨agreesAt, ?_, ?_⟩⟩
    · intro v t known
      exact (agrees v ⟨t, .inl known⟩).trans (joint.1 v t known)
    · intro c seen
      have covered := joint.2.1 c (List.mem_append_left _ seen)
      rcases c with ⟨_ | v, term⟩
      · exact covered
      · exact (agrees v ⟨term, .inr seen⟩).trans covered
    · intro v t bound
      have known : used v := by
        by_cases active : used v
        · exact active
        · simp [middle, active] at bound
      obtain ⟨u, usedBefore⟩ := known
      have finalU : final v = some u := by
        rcases usedBefore with before | seen
        · exact joint.1 v u before
        · exact joint.2.1 (Cell.var v, u) (List.mem_append_left _ seen)
      have equal := Option.some.inj (finalU.symm.trans (agreesAt v t bound))
      subst u
      exact usedBefore
    · intro c present
      exact joint.2.1 c (List.mem_append_right _ present)
    · intro v t bound
      rcases joint.2.2 v t bound with known | mentioned
      · exact .inl ((agrees v ⟨t, .inl known⟩).trans bound)
      · rcases List.mem_append.mp mentioned with earlier | later
        · exact .inl ((agrees v ⟨t, .inr earlier⟩).trans bound)
        · exact .inr later
  · rintro ⟨_, left, right⟩
    exact exact_append left right

theorem exact_nil {V T : Type} (env : Env V T) : Exact env env [] :=
  ⟨fun _ _ h => h, by simp, fun _ _ h => .inl h⟩

/-- Whether any extension of the current environment can satisfy an atom.
Unused variables need not be assigned when checking existence. -/
def Unifiable {V T : Type} (env : Env V T) (coords : List (Cell V T × T)) : Prop :=
  ∃ result, Extends env result ∧ ∀ c ∈ coords, Covers result c

end RuleBinding
