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

/-- Build a projection index only when both the existing projection and the
guaranteed number of names justify it. The list determines output order. -/
def bindingIndexAllowed (columns minimumNames : Nat) : Prop :=
  64 ≤ columns ∧ 64 ≤ minimumNames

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

namespace Request

/-- A token view carries the same range and character sequence as the
materialized token. Comparisons see the sequence; replacement sees the range. -/
def tokenView (source : List Char) (range : Nat × Nat) : Nat × Nat × List Char :=
  (range.1, range.2, (source.drop range.1).take (range.2 - range.1))

theorem tokenView_exact (source : List Char) (range : Nat × Nat) :
    tokenView source range =
      (range.1, range.2, String.ofList ((source.drop range.1).take (range.2 - range.1)) |>.toList) := by
  simp [tokenView]

/-- The edits arrive in source order. Unchanged spans and replacements
concatenate in that order and the original suffix is still emitted. -/
def pathEdits {A : Type} (edits : List (List A × List A)) (suffix : List A) : List A :=
  match edits with
  | [] => suffix
  | (before, replacement) :: rest => before ++ replacement ++ pathEdits rest suffix

theorem pathEdits_acc {A : Type} (edits : List (List A × List A)) (initial suffix : List A) :
    edits.foldl (fun acc (before, replacement) => acc ++ before ++ replacement) initial ++ suffix =
      initial ++ pathEdits edits suffix := by
  induction edits generalizing initial with
  | nil => rfl
  | cons edit rest induction =>
    rcases edit with ⟨before, replacement⟩
    simp only [List.foldl_cons]
    rw [induction]
    simp [pathEdits, List.append_assoc]

/-- A membership cache is sound when it represents the variables already
emitted. The ordered projection itself remains a list. -/
theorem appendBinding_exact {A : Type} [BEq A] (variables : List A) (value : A)
    (present : Bool) (sound : present = variables.contains value) :
    (if present then variables else variables ++ [value]) =
      (if variables.contains value then variables else variables ++ [value]) := by
  rw [sound]

theorem bindingIndex_sparse (columns minimumNames : Nat) (few : minimumNames < 64) :
    ¬ bindingIndexAllowed columns minimumNames :=
  fun indexed => Nat.not_le_of_gt few indexed.2

/-- Resolve a position against the ordered SELECT header before reading
rows. Missing variables and unbound entries keep their separate checks. -/
def readSlot {A : Type} (header : List String) (values : List (Option A)) (name : String) :
    Option A :=
  (header.idxOf? name).bind (fun i => values[i]?.join)

theorem readSlot_exact {A : Type} (header : List String) (values : List (Option A))
    (name : String) (slot : Nat) (resolved : header.idxOf? name = some slot) :
    readSlot header values name = values[slot]?.join := by
  simp [readSlot, resolved]

end Request
