import Std

namespace Request

inductive Mode where
  | publicQuery | selectOnly | derived
  deriving DecidableEq

inductive Kind where
  | select | ask | construct | describe
  deriving DecidableEq

def accepted (mode : Mode) (kind : Kind) (dataset : Bool) : Prop :=
  dataset = false ∧ (kind = .select ∨ (mode = .publicQuery ∧ kind = .ask) ∨
    (mode = .derived ∧ kind = .construct))

/-- For ambiguous spellings, use tokens after prefix expansion. An IRI
    named service:label is data, while SERVICE :endpoint is an operator.
    The parser and token classification are adapter assumptions. -/
def localTokens {T : Type} (keyword qualified : T → Bool) (tokens : List T) : Prop :=
  ∀ t ∈ tokens, keyword t = true → qualified t = true

/-- Preserve solution order, duplicate rows and unbound variables. A bad
    JSON row is an error, so the caller must not expose the partial output. -/
def project {R E : Type} (restrict : R → Except E R) : List R → Except E (List R)
  | [] => .ok []
  | row :: rows => do
    let r ← restrict row
    let tail ← project restrict rows
    return r :: tail

/-- A request fixes the text, view, overlay, parameter tables and original
RDF bindings. Only a SELECT with input bindings can widen its projection. -/
structure Plan (Q B C D E : Type) where
  prepare : Except E Q
  hasBindings : Bool
  select : Q → Bool
  expose : Q → Except E (Q × Option C)
  terms : Except E B
  execute : Q → B → Except E D
  restrict : D → C → Except E D

def run {Q B C D E : Type} (p : Plan Q B C D E) : Except E D := do
  let q ← p.prepare
  let (internal, columns) ←
    if p.hasBindings && p.select q then p.expose q else pure (q, none)
  let bindings ← p.terms
  let output ← p.execute internal bindings
  match columns with
  | some keep => p.restrict output keep
  | none => pure output

/-- A hidden initial binding cannot complete a derived SELECT projection. -/
def derivedColumns (columns : String → Bool) : Prop :=
  ∀ name ∈ ["s", "p", "o"], columns name = true

end Request

namespace Request

/-- After an opening angle bracket, the first closing bracket must precede
any space, control or forbidden delimiter. Escape validity and the choice
between a comparison and a relative IRI belong to the parser. -/
def iriEnd (i : Nat) : List Nat → Option Nat
  | [] => none
  | c :: rest =>
    if c = 62 then some i
    else if c ≤ 32 ∨ c ∈ [34, 60, 94, 96, 123, 124, 125] then none
    else iriEnd (i + 1) rest

def commentEnd (c : Nat) : Prop := c = 10 ∨ c = 13

/-- A cached query has already passed local admission. A focus evaluation
only accepts SELECT, even when a general query previously cached an ASK. -/
def focusPlan (cached : Option Kind) (parse : Unit → Option Kind) : Option Kind :=
  (cached.orElse parse).filter (fun k => decide (k = .select))

theorem focusPlan_hit (kind : Kind) (parse : Unit → Option Kind) :
    focusPlan (some kind) parse = if kind = .select then some kind else none := by
  by_cases h : kind = .select <;> simp [focusPlan, h]

theorem focusPlan_local (kind : Kind) (dataset : Bool)
    (admitted : accepted .publicQuery kind dataset) :
    focusPlan (some kind) (fun _ => none) = some kind ↔ accepted .selectOnly kind dataset := by
  rw [focusPlan_hit]
  have noDataset := admitted.1
  cases kind <;> simp [accepted, noDataset]

end Request
