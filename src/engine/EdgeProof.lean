import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP10

theorem exact_edge (s p o x y z : Nat) :
    Captured.sameEdge s p o x y z = ContractDecisions.sameEdge s p o x y z := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.sameEdge, ContractDecisions.sameEdge, Option.all, and_assoc]

/-- Never merge two physical rows merely because their SPOs agree. -/
theorem physical {α : Type} (rows : List α) (s p o : Nat) (key : α → Nat × Nat × Nat) :
    rows.filter (fun r => Captured.sameEdge s p o (key r).1 (key r).2.1 (key r).2.2) =
    rows.filter (fun r => decide ((s,p,o) = key r)) := by
  induction rows with
  | nil => rfl
  | cons h t ih =>
    simp only [List.filter_cons, ih]
    rw [exact_edge]
    simp [ContractDecisions.sameEdge, Prod.ext_iff]

/-- Select terms before looking up physical IDs. An explicit subject
absent from the Pack must not fall back to the focus. -/
theorem select_terms {α : Type} (subject focus value other : Option α) :
    Captured.subject subject focus = (match subject with | none => focus | some x => some x) ∧
    Captured.object value = value ∧
    Captured.compared value other = (match other with | none => value | some x => some x) := by
  cases subject <;> cases other <;> exact ⟨rfl,rfl,rfl⟩

inductive Status where
  | noValue | noDirectPath | noMatch | matched
  deriving DecidableEq

/-- Each row remains a complete physical row with its own graph, flag
and ordered source IDs. None from lookup is never a match-all pattern. -/
def traceRows {α : Type} (rows : List α) (key : α → Nat × Nat × Nat)
    (lookup : String → Option Nat) (subject path value : Option String) : Status × List α :=
  match Captured.object value with
  | none => (.noValue, [])
  | some v =>
    match path.filter (·.startsWith "<") with
    | none => (.noDirectPath, [])
    | some p =>
      let found := match subject.bind lookup, lookup p, lookup v with
        | some s, some pred, some o =>
          rows.filter fun r => Captured.sameEdge s pred o (key r).1 (key r).2.1 (key r).2.2
        | _, _, _ => []
      (if found.isEmpty then .noMatch else .matched, found)

theorem status {α : Type} (rows : List α) (key : α → Nat × Nat × Nat)
    (lookup : String → Option Nat) (subject path value : Option String) :
    let observed := traceRows rows key lookup subject path value
    (observed.1 = .noValue ↔ value = none) ∧
    (observed.1 = .noDirectPath ↔ value ≠ none ∧ path.filter (·.startsWith "<") = none) ∧
    (observed.1 = .noMatch ↔ value ≠ none ∧ path.filter (·.startsWith "<") ≠ none ∧
      observed.2 = []) ∧ (observed.1 = .matched ↔ observed.2 ≠ []) := by
  simp only [traceRows, Captured.object]
  cases value with
  | none => simp
  | some v =>
    cases path.filter (·.startsWith "<") with
    | none => simp
    | some p =>
      dsimp
      split <;> simp_all <;> split <;> simp

theorem attribution {α : Type} (rows : List α) (key : α → Nat × Nat × Nat)
    (lookup : String → Option Nat) (subject path value : Option String) (r : α) :
    r ∈ (traceRows rows key lookup subject path value).2 ↔
      r ∈ rows ∧ subject.bind lookup = some (key r).1 ∧
      (path.filter (·.startsWith "<")).bind lookup = some (key r).2.1 ∧
      value.bind lookup = some (key r).2.2 := by
  simp only [traceRows, Captured.object]
  cases value with
  | none => simp
  | some v =>
    cases path.filter (·.startsWith "<") with
    | none => simp
    | some p =>
      simp only [Option.bind_some]
      cases subject.bind lookup <;> cases lookup p <;> cases lookup v <;>
        simp [Captured.sameEdge, Option.all, and_assoc]

theorem closed_missing {α : Type} (rows : List α) (key : α → Nat × Nat × Nat)
    (lookup : String → Option Nat) (subject : String) (focus path value : Option String)
    (missing : lookup subject = none) :
    (traceRows rows key lookup (Captured.subject (some subject) focus) path value).2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row
  rw [attribution]
  simp [Captured.subject, missing]

/-- The two name spaces are disjoint even when both tables use slot zero.
The interpreter keeps the decimal suffix as a number until JSON formatting. -/
def ref (external : Bool) (i : Nat) : String × Nat :=
  (if external then Captured.shapeTag else Captured.packTag, i)

theorem local_identity (a b : Bool) (i j : Nat) :
    ref a i = ref b j ↔ a = b ∧ i = j := by
  cases a <;> cases b <;> simp [ref, Captured.packTag, Captured.shapeTag]

/-- For embedded Shapes the index is over asserted rows only. For external
Shapes observation happens before graph deduplication, once per source. -/
structure Definition where
  term : String
  asserted : Bool
  origins : List Nat

def definitions (embedded : List Definition) (external : Option (List (String × Nat)))
    (term : String) : List (String × Nat) :=
  let ids : List Nat := match external with
    | some pairs => (pairs.filter (fun t : String × Nat => t.1 == term)).map Prod.snd
    | none => (embedded.filter fun r : Definition => r.asserted && r.term == term).flatMap Definition.origins
  ids.eraseDups.map (ref external.isSome)

theorem external_sources (embedded : List Definition) (pairs : List (String × Nat))
    (term : String) (i : Nat) :
    ref true i ∈ definitions embedded (some pairs) term ↔ (term, i) ∈ pairs := by
  simp [definitions, List.mem_map, local_identity]

theorem embedded_sources (embedded : List Definition) (term : String) (i : Nat) :
    ref false i ∈ definitions embedded none term ↔
      ∃ row ∈ embedded, row.asserted = true ∧ row.term = term ∧ i ∈ row.origins := by
  simp [definitions, List.mem_map, local_identity]
  grind

/-- Annotation is an extension of every violation, never a second pass
through validation or a new grouping of the original rows. -/
theorem preserves {α β : Type} (rows : List α) (evidence : α → β) :
    (Captured.annotate evidence rows).map Prod.fst = rows := by
  simp [Captured.annotate, Function.comp_def]

theorem comparison {α : Type} (rows : List α) (key : α → Nat × Nat × Nat)
    (lookup : String → Option Nat) (subject focus value other : Option String) (property : String)
    (direct : property.startsWith "<" = true) (r : α) :
    let s := Captured.subject subject focus
    let o := Captured.compared value other
    r ∈ (traceRows rows key lookup s (some property) o).2 ↔
      r ∈ rows ∧ (subject <|> focus).bind lookup = some (key r).1 ∧
      lookup property = some (key r).2.1 ∧ (other <|> value).bind lookup = some (key r).2.2 := by
  simp only [attribution, Option.filter, direct]
  rfl

theorem counter10focus : Captured.subject (some 2) (some 1) = some 2 := by decide
theorem counter10tag : ref true 0 ≠ ref false 0 := by decide

theorem counter10 : Captured.sameEdge 1 2 3 1 2 4 = false := by decide

end CoreV4.AP10
