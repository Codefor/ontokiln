import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP12

theorem all_used (n : Nat) (used : List Nat) :
    Captured.allUsed n used = ContractDecisions.allUsed n used := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.allUsed, ContractDecisions.allUsed]

theorem replay (n cap : Nat) (doc sha d h : String) :
    (Captured.exhausted n cap = false ↔ n ≤ cap) ∧
    (Captured.source doc sha d h = true ↔ doc = d ∧ sha = h) := by
  simp [Captured.exhausted, Captured.source]

/-- An edge from a premise to a later consumer. -/
inductive Supports (uses : Nat → Nat → Prop) (goal : Nat) : Nat → Prop
  | target : Supports uses goal goal
  | via {i j} : uses j i → Supports uses goal j → Supports uses goal i

/-- An unused but valid row is different from an invalid premise. The
backwards reference bound makes checking direct uses enough for reachability. -/
theorem connected (goal : Nat) (used : List Nat) (uses : Nat → Nat → Prop)
    (marks : ∀ i ∈ used, ∃ j, j ≤ goal ∧ i < j ∧ uses j i)
    (checked : Captured.allUsed (goal + 1) used = true) :
    ∀ i ≤ goal, Supports uses goal i := by
  rw [all_used] at checked
  simp [ContractDecisions.allUsed] at checked
  suffices ∀ k i, i ≤ goal → goal - i ≤ k → Supports uses goal i from
    fun i hi => this goal i hi (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have : i = goal := by omega
    subst i
    exact .target
  | succ k ih =>
    intro i hi hk
    by_cases eq : i = goal
    · subst i
      exact .target
    obtain ⟨j, hj, strict, usedBy⟩ := marks i (checked i (by omega))
    exact .via usedBy (ih j hj (by omega))

theorem counter12 : Captured.allUsed 2 [] = false := by decide

/-- The grammar distinguishes asserted leaves from ordered rule applications.
A rule instance is represented after forward binding, as an ordered tuple
of premise row IDs, head row ID, and the resulting slot assignment. -/
abbrev Bindings := List (String × Option String)
structure Applied where
  id : String
  premises : List Nat
  head : Nat
  slots : Bindings
  deriving DecidableEq

inductive Evidence where
  | leaf (doc sha : String)
  | rule (id : String) (refs : List Nat) (slots : Bindings)

structure Line where
  row : Nat
  evidence : Evidence

def refs (l : Line) : List Nat :=
  match l.evidence with
  | .leaf .. => []
  | .rule _ is _ => is

def Valid (sources : Nat → List (String × String)) (ground : Applied → Bool)
    (prior : List Nat) (l : Line) : Prop :=
  l.row ∉ prior ∧ match l.evidence with
    | .leaf doc sha => (doc,sha) ∈ sources l.row
    | .rule id is slots =>
      sources l.row = [] ∧ ∃ rows, is.mapM (prior[·]?) = some rows ∧
        ground ⟨id,rows,l.row,slots⟩ = true

def Acceptable (sources : Nat → List (String × String)) (ground : Applied → Bool)
    (goal cap : Nat) (lines : List Line) : Prop :=
  lines.length ≤ cap ∧ (lines.map Line.row).getLast? = some goal ∧
  (∀ pre l post, lines = pre ++ l::post → Valid sources ground (pre.map Line.row) l) ∧
  ∀ i, i + 1 < lines.length → ∃ l ∈ lines, i ∈ refs l

example : Acceptable (fun _ => [("d","h")]) (fun _ => false) 7 1
    [⟨7,.leaf "d" "h"⟩] := by
  refine ⟨by decide, rfl, ?_, by simp⟩
  intro pre l post eq
  cases pre <;> simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  simp [Valid]

example (sources ground) : ¬Acceptable sources ground 7 2
    [⟨6,.leaf "d" "h"⟩,⟨7,.leaf "d" "h"⟩] := by
  intro ok
  simpa [refs] using ok.2.2.2 0 (by decide)

theorem receipt (format profile current fp stored src tree computed : String) (original : Bool) :
    (Captured.receipt format profile current fp stored src tree &&
      !Captured.recipeRejected original computed stored) = true ↔
    format = "ontokiln-recipe/v1" ∧ profile = current ∧ fp = stored ∧ src = tree ∧
      (original = true ∨ computed = stored) := by
  simp [Captured.receipt, Captured.recipeRejected]
  grind

theorem arity (asserted : Bool) (n k : Nat) :
    Captured.refusedRule asserted n k = false ↔ asserted = false ∧ n = k := by
  simp [Captured.refusedRule]

variable (sources : Nat → List (String × String)) (ground : Applied → Bool)

def lineOK (prior : List Nat) (l : Line) :=
  !prior.contains l.row && match l.evidence with
  | .leaf d h => (sources l.row).any fun (doc,sha) => Captured.source doc sha d h
  | .rule id is slots =>
    (sources l.row).isEmpty &&
      (is.mapM (prior[·]?)).any fun rows => ground ⟨id,rows,l.row,slots⟩

theorem line_iff (prior : List Nat) (l : Line) :
    lineOK sources ground prior l = true ↔ Valid sources ground prior l := by
  cases l with
  | mk row ev =>
    cases ev <;> simp [lineOK, Valid, List.any_eq_true, Captured.source, Option.any_eq_true] <;> grind

def replayLines (prior : List Nat) : List Line → Bool
  | [] => true
  | l::ls => lineOK sources ground prior l && replayLines (prior ++ [l.row]) ls

theorem replay_lines (prior : List Nat) (ls : List Line) :
    replayLines sources ground prior ls = true ↔
      ∀ pre l post, ls = pre ++ l::post → Valid sources ground (prior ++ pre.map Line.row) l := by
  induction ls generalizing prior with
  | nil => simp [replayLines]
  | cons a rest ih =>
    rw [replayLines, Bool.and_eq_true, line_iff, ih]
    constructor
    · rintro ⟨ok, tail⟩ pre l post eq
      cases pre with
      | nil => simp at eq; rw [← eq.1]; simpa using ok
      | cons b bs =>
        simp at eq
        obtain ⟨rfl, h⟩ := eq
        simpa using tail bs l post h
    · intro all
      exact ⟨by simpa using all [] a rest rfl,
        fun pre l post eq => by simpa using all (a::pre) l post (by simp [eq])⟩

def validate (goal cap : Nat) (ls : List Line) :=
  !Captured.exhausted ls.length cap && (ls.map Line.row).getLast? == some goal &&
  replayLines sources ground [] ls && Captured.allUsed ls.length (ls.flatMap refs)

theorem acceptance (goal cap : Nat) (ls : List Line) :
    validate sources ground goal cap ls = true ↔ Acceptable sources ground goal cap ls := by
  simp [validate, Acceptable, Captured.exhausted, replay_lines, all_used,
    ContractDecisions.allUsed, List.all_eq_true, and_assoc,
    show ∀ i, i < ls.length - 1 ↔ i + 1 < ls.length from fun _ => by omega]

theorem generation (candidate : Option (List Line)) (goal cap : Nat) (ls : List Line) :
    Captured.deliverProof (validate sources ground goal cap) candidate = some ls ↔
      candidate = some ls ∧ Acceptable sources ground goal cap ls := by
  cases candidate <;> simp [Captured.deliverProof, ← acceptance] <;> grind

theorem counter12fp : Captured.recipeRejected false "a" "a" = false := by decide

theorem recipe_spec (old : Bool) (current saved : String) :
    (!Captured.recipeRejected old current saved) =
      ContractDecisions.consistent old (decide (current = saved)) := by
  simp [Captured.recipeRejected, ContractDecisions.consistent]

/-- The grounded program is the set of instances obtained after matching
the ordered body, checking filters and materializing the head and bindings.
No rule step may use a fact outside the preceding prefix. -/
inductive Entailed (src : Nat → List (String × String)) (program : List Applied) : Nat → Prop
  | leaf {row d h} : (d,h) ∈ src row → Entailed src program row
  | rule (instance_ : Applied) : instance_ ∈ program →
      (∀ row ∈ instance_.premises, Entailed src program row) →
      Entailed src program instance_.head

private theorem referenced (prior indices rows : List Nat)
    (ok : indices.mapM (prior[·]?) = some rows) :
    ∀ q ∈ rows, q ∈ prior := by
  induction indices generalizing rows with
  | nil => simp at ok; subst rows; simp
  | cons i is ih =>
    cases h : prior[i]? with
    | none => simp [h] at ok
    | some x =>
      cases e : is.mapM (prior[·]?) with
      | none => simp [h,e] at ok
      | some xs =>
        simp [h,e] at ok
        cases ok
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hx
        · exact List.mem_of_getElem? h
        · exact ih xs e q hx

theorem sound (program : List Applied) (goal cap : Nat) (ls : List Line)
    (ok : validate sources (fun a => decide (a ∈ program)) goal cap ls = true) :
    Entailed sources program goal := by
  have last := ((acceptance _ _ _ _ _).mp ok).2.1
  have valid : replayLines sources (fun a => decide (a ∈ program)) [] ls = true :=
    by simp only [validate,Bool.and_eq_true] at ok; exact ok.1.2
  suffices ∀ (rest : List Line) (pre : List Nat), (∀ q ∈ pre, Entailed sources program q) →
      replayLines sources (fun a => decide (a ∈ program)) pre rest = true →
      ∀ q ∈ rest.map Line.row, Entailed sources program q from
    this ls [] (by simp) valid goal (List.mem_of_getLast? last)
  intro rest
  induction rest with
  | nil => simp
  | cons l tail ih =>
    intro pre known success q hq
    rw [replayLines,Bool.and_eq_true, line_iff] at success
    have current : Entailed sources program l.row := by
      have evidence := success.1.2
      cases e : l.evidence with
      | leaf d h => rw [e] at evidence; exact .leaf evidence
      | rule id is slots =>
        rw [e] at evidence
        obtain ⟨_,rows,reads,mem⟩ := evidence
        exact .rule ⟨id,rows,l.row,slots⟩ (of_decide_eq_true mem)
          (fun p hp => known p (referenced _ _ _ reads p hp))
    simp only [List.map_cons,List.mem_cons] at hq
    rcases hq with rfl|later
    · exact current
    · apply ih (pre ++ [l.row]) _ success.2 q later
      simp
      grind

end CoreV4.AP12
