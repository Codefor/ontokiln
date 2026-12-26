import Std

/-! One row per selected shape in coverage, including shapes with no targets.
The same focus in two shapes counts twice. Violations are set-valued, ordered
by their JSON text. A failed visit or delayed data error invalidates the report. -/
namespace ShaclReport

structure Group (T : Type) where
  shape : T
  nodes : List T

def jobs {T : Type} (groups : List (Group T)) : List (T × T) :=
  groups.flatMap fun g => g.nodes.map (g.shape, ·)

structure Summary (T R : Type) where
  coverage : List (Group T)
  checked : Nat
  targets : Nat
  violations : List R
  count : Nat
  conforms : Bool

variable {T S R E : Type}

abbrev Visit (T S R E : Type) := S → T → T → Except E (List R × S)

def evaluate (visit : Visit T S R E) (s : S) : List (T × T) → Except E (List R × S)
  | [] => .ok ([], s)
  | (shape,node) :: todo =>
    match visit s shape node with
    | .error e => .error e
    | .ok (rows, next) => (evaluate visit next todo).map fun (more, last) => (rows ++ more, last)

def summarize [BEq R] (key : R → String) (groups : List (Group T)) (rows : List R) :
    Summary T R :=
  let distinct := (rows.mergeSort (fun a b => decide (key a ≤ key b))).eraseDups
  ⟨groups, groups.length, (jobs groups).length, distinct, distinct.length, distinct.isEmpty⟩

def expected [BEq R] (key : R → String) (visit : Visit T S R E)
    (check : S → Except E Unit) (s : S) (groups : List (Group T)) : Except E (Summary T R) :=
  match evaluate visit s (jobs groups) with
  | .error e => .error e
  | .ok (rows, last) => (check last).map fun _ => summarize key groups rows

/-- Once evaluation succeeds, both report checkpoints must pass before the
    original summary may be returned. A failed evaluation takes precedence. -/
def reportCheck {C : Type} (poll : C → Except E C) (c : C)
    (result : Except E (Summary T R)) : Except E (Summary T R) :=
  match result with
  | .error e => .error e
  | .ok summary =>
    (poll c).bind fun next => (poll next).map fun _ => summary

theorem membership [BEq R] [LawfulBEq R] (key : R → String)
    (gs : List (Group T)) (rows : List R) (r : R) :
    r ∈ (summarize key gs rows).violations ↔ r ∈ rows := by
  simp [summarize]

theorem distinct [BEq R] [LawfulBEq R] (key : R → String)
    (gs : List (Group T)) (rows : List R) :
    (summarize key gs rows).violations.Nodup := by
  have loop (xs seen : List R) (ok : seen.Nodup) :
      (List.eraseDupsBy.loop (· == ·) xs seen).Nodup := by
    induction xs generalizing seen with
    | nil =>
      simp only [List.eraseDupsBy.loop, List.Nodup, List.pairwise_reverse]
      exact ok.imp (fun h => Ne.symm h)
    | cons x xs ih =>
      rw [List.eraseDupsBy.loop]
      split
      · exact ih _ ok
      · rename_i fresh
        simp at fresh
        exact ih _ (List.nodup_cons.mpr ⟨fun h => fresh x h rfl, ok⟩)
  exact loop _ [] (by simp)

theorem conforms_iff [BEq R] [LawfulBEq R] (key : R → String)
    (gs : List (Group T)) (rows : List R) :
    (summarize key gs rows).conforms = true ↔ rows = [] := by
  change (summarize key gs rows).violations.isEmpty = true ↔ _
  rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  simp only [membership]

end ShaclReport
