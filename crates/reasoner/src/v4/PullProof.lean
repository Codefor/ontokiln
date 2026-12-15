import GraphProjectionRust
import crates.pack.src.v4.Iteration

/-! Q4. Pull the captured Rust loops one successful step at a time.
The iterator type is generic, as in Rust. A complete input trace includes
the first None. We require no behavior after it, even for the Pack side
of the concatenation. CursorProof instantiates both Pack iterators. -/
open Aeneas Aeneas.Std ontokiln_reasoner.v4
namespace DatasetRoute.Pull

abbrev Reader (S X : Type) := core.iter.traits.iterator.Iterator S X
abbrev Row (T : Type) := Array (overlay.Encoded T) 3#usize
abbrev Physical := Array U32 3#usize
abbrev Quad := Usize × Array U32 4#usize
abbrev Named (T : Type) := Row T × overlay.Encoded T

variable {S I A T X Y Z : Type}

def step (pull : S → Result (Option X × S)) (s : S) (out : Option X) (t : S) :=
  pull s = .ok (out, t)

abbrev Reads (pull : S → Result (Option X × S)) := Iteration.Emits (step pull)

private theorem same {pull : S → Result (Option X × S)} {s t : S} {xs : List X}
    (eq : pull s = pull t) (h : Reads pull t xs) : Reads pull s xs := by
  cases xs <;> simpa only [Reads, Iteration.Emits, step, eq] using h

/-- Each kept row stops the current pull. Skipping a row must continue
from its successor, and exhaustion must be returned to the caller. -/
private theorem filtered (read : Reader I Y) (pull : I → Result (Option Z × I))
    (encode : X → Y) (keep : X → Option Z) (xs : List X) (s : I)
    (source : Reads read.next s (xs.map encode))
    (done : ∀ a b, read.next a = .ok (none, b) → pull a = .ok (none, b))
    (advance : ∀ x ∈ xs, ∀ a b, read.next a = .ok (some (encode x), b) →
      pull a = match keep x with
        | none => pull b
        | some z => .ok (some z, b)) :
    Reads pull s (xs.filterMap keep) := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨t, h⟩ := source
    exact ⟨t, done s t h⟩
  | cons x xs ih =>
    obtain ⟨t, h, tail⟩ := source
    have p := ih t tail (fun y hy => advance y (by simp [hy]))
    have eq := advance x (by simp) s t h
    cases hx : keep x with
    | none =>
      rw [List.filterMap_cons, hx]
      exact same (by simpa [hx] using eq) p
    | some z =>
      rw [List.filterMap_cons, hx]
      exact ⟨t, by simpa [step, hx] using eq, p⟩

theorem named (read : Reader I Quad) (d : U32) (s : I) (xs : List Quad)
    (keep : Quad → Option (Named T)) (source : Reads read.next s xs)
    (project : ∀ x ∈ xs, delivery.project T x.2 d = .ok (keep x)) :
    Reads (fun i => delivery.next_named T read i d) s (xs.filterMap keep) := by
  apply filtered read _ id keep xs s (by simpa using source)
  · intro a b h
    unfold delivery.next_named
    rw [delivery.next_named_loop.eq_def, h]
    simp
  · intro x hx a b h
    change read.next a = .ok (some x, b) at h
    unfold delivery.next_named
    rw [delivery.next_named_loop.eq_def, h, Aeneas.Std.bind_ok]
    rcases x with ⟨n, q⟩
    have eq : delivery.project T q d = .ok (keep (n,q)) := project _ hx
    simp [eq]
    cases keep (n,q) <;> rfl

theorem added (eq : overlay.Equal T) (read : Reader I (Row T))
    (pattern : Array (Option (overlay.Encoded T)) 3#usize)
    (s : I) (xs : List X) (encode : X → Row T) (accept : X → Bool)
    (source : Reads read.next s (xs.map encode))
    (matchesRow : ∀ x ∈ xs, overlay.matches eq pattern (encode x) = .ok (accept x)) :
    Reads (fun i => delivery.next_added eq (core.borrow.Borrow.Blanket _) read i pattern)
      s ((xs.filter accept).map encode) := by
  let f (x : X) := if accept x then some (encode x) else none
  have out : (xs.filter accept).map encode = xs.filterMap f := by
    clear source matchesRow
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.filterMap_cons, f]
      split <;> simp_all <;> rfl
  rw [out]
  apply filtered read _ encode f xs s source
  · intro a b h
    unfold delivery.next_added
    rw [delivery.next_added_loop.eq_def, h]
    simp
  · intro x hx a b h
    unfold delivery.next_added
    rw [delivery.next_added_loop.eq_def, h, Aeneas.Std.bind_ok]
    simp [core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow, matchesRow x hx, f]
    split <;> rfl

theorem base (rows : overlay.Rows S T) (read : Reader I Physical) (bag : S)
    (s : I) (xs : List X) (encode : X → Physical) (keep : X → Option (Row T))
    (source : Reads read.next s (xs.map encode))
    (membership : ∀ x ∈ xs, overlay.base rows bag (encode x) = .ok (keep x)) :
    Reads (fun i => delivery.next_base rows read i bag) s (xs.filterMap keep) := by
  apply filtered read _ encode keep xs s source
  · intro a b h
    unfold delivery.next_base
    rw [delivery.next_base_loop.eq_def, h]
    simp
  · intro x hx a b h
    unfold delivery.next_base
    rw [delivery.next_base_loop.eq_def, h, Aeneas.Std.bind_ok]
    simp [membership x hx]
    cases keep x <;> rfl

def unionStep (rows : overlay.Rows S T) (read : Reader I Physical) (extra : Reader A (Row T))
    (bag : S) (state : Option I × A) :=
  delivery.next_union rows read extra state.1 bag state.2

theorem append (rows : overlay.Rows S T) (read : Reader I Physical) (extra : Reader A (Row T))
    (bag : S) (i : I) (a : A) (xs ys : List (Row T))
    (left : Reads (fun s => delivery.next_base rows read s bag) i xs)
    (right : Reads extra.next a ys) :
    Reads (unionStep rows read extra bag) (some i, a) (xs ++ ys) := by
  have second (a : A) (ys : List (Row T)) (h : Reads extra.next a ys) :
      Reads (unionStep rows read extra bag) (none, a) ys := by
    induction ys generalizing a with
    | nil =>
      obtain ⟨t, ht⟩ := h
      exact ⟨(none,t), by simp [step, unionStep, delivery.next_union, show extra.next a = _ from ht]⟩
    | cons y ys ih =>
      obtain ⟨t, ht, tail⟩ := h
      exact ⟨(none,t), by simp [step, unionStep, delivery.next_union, show extra.next a = _ from ht], ih t tail⟩
  induction xs generalizing i with
  | nil =>
    obtain ⟨t, ht⟩ := left
    apply same _ (second a ys right)
    simp [unionStep, delivery.next_union, show delivery.next_base rows read i bag = _ from ht]
  | cons x xs ih =>
    obtain ⟨t, ht, tail⟩ := left
    exact ⟨(some t,a), by simp [step, unionStep, delivery.next_union,
      show delivery.next_base rows read i bag = _ from ht], ih t tail⟩

end DatasetRoute.Pull
