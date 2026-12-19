import src.engine.ReadContract
import src.engine.Analysis

/-! Public example used on both sides of the differential test. No Rust
responses or serialized Pack bytes are used to construct the answer key. -/
namespace RDF.Product.Sample
open Reference Algebra

set_option maxHeartbeats 5000000

def iri (name : String) := Term.resource (.iri ("urn:" ++ name))
def fact (s p o : String) (g : Option Resource := none) : Quad :=
  ⟨g, ⟨.iri ("urn:" ++ s), "urn:" ++ p, iri o⟩⟩

def atom (p : String) : Datalog.Atom :=
  ⟨.fixed none, .var "s", .fixed (some (iri p)), .var "o"⟩

def program : List Datalog.Rule := [⟨"link", atom "linked", [atom "base"], []⟩]

def shared : List Occurrence :=
  [("other", ⟨none, ⟨.iri "urn:a", "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", iri "Wanted"⟩⟩),
   ("other", fact "a" "base" "x"), ("other", fact "a" "base" "x" (some (.iri "urn:g")))]

def before : Replay.Context := ⟨"before", [
  ("data", fact "a" "base" "x"), ("data", fact "a" "base" "y"),
  ("data", fact "b" "base" "x")] ++ shared, program⟩

def after : Replay.Context := ⟨"after", [
  ("data", fact "a" "base" "x"), ("data", fact "a" "linked" "x"),
  ("data", fact "c" "base" "y")] ++ shared, program⟩

def plan (rows : Engine) (v : View) (bindings : Bag := [[]]) : Bag :=
  query rows v fun d =>
    select (bgp d [⟨none, .var "s", .fixed (iri "linked"), .var "o"⟩] bindings) ["s"]

def bound (rows : Engine) := plan rows .closure [[("o", iri "y")]]

def withTable (rows : Engine) :=
  (values ["o"] [[some (iri "y")], [none], [some (iri "y")]]).map (fun bag => plan rows .closure bag)

def fromGraph (rows : Engine) : Bag :=
  query rows .closure fun d =>
    select (bgp d [⟨some (.fixed (iri "g")), .var "s", .fixed (iri "base"), .fixed (iri "x")⟩]) ["s"]

def staging : Derived.Query :=
  ⟨[⟨none, .var "s", .fixed (iri "linked"), .fixed (iri "y")⟩], [[]], ["s"], false,
    some [(.var "s", .fixed (iri "temp"), .fixed (iri "y"))]⟩

def askTemp (d : Data) :=
  bgp d [⟨none, .fixed (iri "a"), .fixed (iri "temp"), .fixed (iri "y")⟩]

def staged (rows : Engine) :=
  (chain rows .closure [Derived.asset staging] ⟨1, 1⟩ askTemp).map ask

def valid (rows : Engine) :=
  validate rows [.node (iri "a")] none
    (Validation.shape (some (.pred "urn:linked")) [Validation.cardinality 2])

def goal := fact "a" "linked" "y"
def evidence : Replay.Certificate :=
  ⟨"before", [.leaf "data" (fact "a" "base" "y"),
    .derive "link" [0] [("s", some (iri "a")), ("o", some (iri "y"))] goal]⟩

theorem accepted : Replay.check before goal evidence 64 = .accepted := by decide +kernel

theorem kept : Safe before [goal] := by
  apply replay_safe
  intro q h
  simp at h
  exact h.symm ▸ (show ∃ c n, Replay.check before goal c n = .accepted from ⟨evidence, 64, accepted⟩)

-- A previously justified conclusion may no longer be reused, even though
-- the program, the target predicate and the number of source documents agree.
theorem withdrawn : ¬ Safe after [goal] := by
  intro safe
  have member := (Datalog.closure_exact _ _ _).mpr (safe goal (by simp))
  have absent : goal ∉ Rules.evaluate (Replay.seed after) (Datalog.clauses (ground after)) := by
    decide +kernel
  exact absent member

theorem changed_ownership :
    goal ∉ Replay.seed before ∧ fact "a" "linked" "x" ∉ Replay.seed before ∧
      fact "a" "linked" "x" ∈ Replay.seed after := by decide +kernel

theorem missing_duplicate :
    ProductDiff.check ["a","a","b"] ["a","c"] 0 ⟨⟨1, []⟩, ⟨1, []⟩, true⟩ = false ∧
    ProductDiff.check ["a","a","b"] ["a","c"] 0 ⟨⟨2, []⟩, ⟨1, []⟩, true⟩ = true ∧
    ProductDiff.check ["a","b"] ["b","a"] 1 ⟨⟨0, []⟩, ⟨0, []⟩, false⟩ = false := by
  decide +kernel

open ProductControl in
theorem stopped :
    publish { cap := fun _ => some 1 } [.work .join 1, .work .join 2, .cancel]
      (some (.ask true : Answer Nat)) = .stopped (.work .join 2) ∧
    forAnalysis (publish { rows := some 1, truncate := true } []
      (some (.select [1,2]))) = none := by decide +kernel

-- Pin concrete observations independently of the Rust witness and its decoder.
theorem owned :
    (full before).map (fun e => (plan e .inferred).length) = some 3 ∧
    (full after).map (fun e => (plan e .inferred).length) = some 1 ∧
    (full after).map (fun e => (plan e .closure).length) = some 2 := by decide +kernel
theorem inputs :
    ((full before).bind withTable).map List.length = some 5 ∧
    ((full after).bind withTable).map List.length = some 4 ∧
    (full before).map fromGraph = some [[("s", iri "a")]] ∧
    (values ["o"] [[none, none]]) = none := by decide +kernel
theorem violation :
    (full before).bind valid = some true ∧
    (full after).bind valid = some false := by decide +kernel
theorem overlay :
    (full before).bind staged = some true ∧ (full after).bind staged = some false := by decide +kernel

theorem retained_after_promotion : Safe after [fact "a" "linked" "x"] := by
  intro q member _ model
  exact model.1 q (by simp at member; subst q; decide +kernel)

theorem invalid_program : full {before with rules := program ++ program} = none := by
  rw [build_rejected]
  exact Or.inl (by decide +kernel)

open ProductAnalysis ProductControl

def analysisBudget (n facts intermediate : Nat) : Budget :=
  { worlds := n, buffer := some 1, cap := fun
    | .facts => some facts
    | .intermediate => some intermediate
    | _ => none }

-- One injected input per completion. The buffer is reusable between two
-- serial runs, whereas the input and intermediate charges accumulate.
def completion (truth : Bool) (trace : List Demand := []) : Run :=
  { read := {raw := some (.ask truth), trace}
    charge := fun
      | .facts | .intermediate => 1
      | _ => 0
    peak := 1 }

def pair : List Scenario.Axis := [⟨"<urn:key>", ["<urn:a>", "<urn:c>"], none⟩]

def mixed : Scenario.Report :=
  ⟨[([("<urn:key>", "<urn:a>")], ["true"]), ([("<urn:key>", "<urn:c>")], [])],
    [⟨"true", 0, 1, false, [⟨"<urn:key>", 0, 1⟩]⟩], ["<urn:key>"], ["<urn:key>"], some .mixed⟩

theorem noPartial :
    let run := fun w => completion (w == [("<urn:key>", "<urn:a>")]) []
    let gate := fun n f i => scenario pair true run (analysisBudget n f i) mixed
    gate 2 2 2 = true ∧ gate 1 2 2 = false ∧ gate 2 1 2 = false ∧ gate 2 2 1 = false ∧
    scenario pair true (fun w => if w == [("<urn:key>", "<urn:c>")] then
      completion false [.cancel] else run w) (analysisBudget 2 2 2) mixed = false := by
  decide +kernel

end RDF.Product.Sample
