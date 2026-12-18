import examples.Derivation

/-! Batch replay. The index supplies only offsets, never trusted facts.
The input digest and rule list remain those of the full context. -/
namespace RDF.Replay
open Datalog

/-- Fail before pairing if a batch is empty or either side has extra rows.
Individual rejections occupy their original positions. -/
def checkRows {α β : Type} (one : α → β → Verdict) (targets : List α) (certs : List β) :
    Except Verdict (List Verdict) :=
  if targets.length = 0 ∨ targets.length ≠ certs.length then .error .invalid
  else .ok (targets.zipWith one certs)

theorem checkRows_invalid {α β : Type} (one : α → β → Verdict) (targets : List α) (certs : List β) :
    checkRows one targets certs = .error .invalid ↔
      targets.length = 0 ∨ targets.length ≠ certs.length := by
  unfold checkRows
  split
  next h => exact ⟨fun _ => h, fun _ => rfl⟩
  next h => exact ⟨fun e => by contradiction, fun bad => False.elim (h bad)⟩

theorem checkRows_exact {α β : Type} (one : α → β → Verdict) (targets : List α) (certs : List β)
    (rows : List Verdict) (ok : checkRows one targets certs = .ok rows) :
    0 < rows.length ∧ rows.length = targets.length ∧ rows.length = certs.length ∧
    ∀ i : Nat, rows[i]? = match targets[i]?, certs[i]? with
      | some t, some c => some (one t c)
      | _, _ => none := by
  unfold checkRows at ok
  split at ok
  · contradiction
  next h =>
    cases ok
    refine ⟨?_, ?_, ?_, fun _ => List.getElem?_zipWith⟩ <;> rw [List.length_zipWith] <;> omega

private def selected (sources : Array (String × Quad)) (lookup : String → Quad → Option Nat)
    (steps : List Step) : List (String × Quad) :=
  steps.filterMap fun
    | .leaf doc q => (lookup doc q).bind (fun i => sources[i]?)
    | .derive .. => none

/-- Replay against the actual rows at the suggested offsets. The checker
still checks the document and the entire quad of every leaf. -/
def checkIndexed (digest : String) (rules : List Rule) (sources : Array (String × Quad))
    (lookup : String → Quad → Option Nat) (target : Quad) (cert : Certificate)
    (limit : Nat) : Verdict :=
  check ⟨digest, selected sources lookup cert.steps, rules⟩ target cert limit

private theorem selected_subset (sources : Array (String × Quad))
    (lookup : String → Quad → Option Nat) (steps : List Step) :
    selected sources lookup steps ⊆ sources.toList := by
  intro row h
  obtain ⟨s, _, hs⟩ := List.mem_filterMap.mp h
  cases s with
  | derive => contradiction
  | leaf doc q =>
    obtain ⟨i, _, hi⟩ := Option.bind_eq_some_iff.mp hs
    exact List.mem_of_getElem? (Array.getElem?_toList.trans hi)

private theorem seed_subset {small full : List (String × Quad)} (h : small ⊆ full) :
    small.map Prod.snd ⊆ full.map Prod.snd := by
  intro q hq
  obtain ⟨row, hr, eq⟩ := List.mem_map.mp hq
  exact List.mem_map.mpr ⟨row, h hr, eq⟩

-- Adding sources can only enlarge the active domain. In particular a
-- legal assignment in the selected rows remains legal in the full input.
private theorem assignment_mono {small full : List Quad} (h : small ⊆ full)
    (rules : List Rule) {ns : List String} {σ : Env}
    (ok : Assignment (domain small rules) ns σ) :
    Assignment (domain full rules) ns σ := by
  refine ⟨fun x hx => ?_, ok.2⟩
  have mem := ok.1 x hx
  simp only [domain, mem_distinct, List.mem_cons, List.mem_append] at mem ⊢
  rcases mem with (empty | fromSeed) | fromRules
  · exact Or.inl (Or.inl empty)
  · obtain ⟨q, hq, hit⟩ := List.mem_flatMap.mp fromSeed
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨q, h hq, hit⟩))
  · exact Or.inr fromRules

private theorem consequence_mono {small full : List Quad} (h : small ⊆ full)
    {rules : List Rule} {q : Quad} (ok : consequence small rules q) :
    consequence full rules q := by
  intro m model
  apply ok m
  exact ⟨fun f hf => model.1 f (h hf),
    fun r hr σ legal => model.2 r hr σ (assignment_mono h rules legal)⟩

/-- No correctness assumption on lookup. A wrong, missing or out-of-bounds
offset may prevent acceptance but cannot justify an unsupported target. -/
theorem indexed_entails (digest : String) (rules : List Rule) (sources : Array (String × Quad))
    (lookup : String → Quad → Option Nat) (target : Quad) (cert : Certificate) (limit : Nat)
    (ok : checkIndexed digest rules sources lookup target cert limit = .accepted) :
    consequence (sources.toList.map Prod.snd) rules target :=
  consequence_mono (seed_subset (selected_subset sources lookup cert.steps))
    (accepted_entails ⟨digest, selected sources lookup cert.steps, rules⟩ target cert limit ok)

/-- The ordered justifications and all intermediate consequences lift to
the full input, including branches unused by the final conclusion. -/
theorem indexed_trace (digest : String) (rules : List Rule) (sources : Array (String × Quad))
    (lookup : String → Quad → Option Nat) (target : Quad) (cert : Certificate) (limit : Nat)
    (ok : checkIndexed digest rules sources lookup target cert limit = .accepted) :
    cert.steps.getLast?.map result = some target ∧
    ∀ (i : Nat) (step : Step), cert.steps[i]? = some step →
      Justified ⟨digest, sources.toList, rules⟩ cert.steps i step ∧
      consequence (sources.toList.map Prod.snd) rules (result step) := by
  obtain ⟨goal, trace⟩ := accepted_trace ⟨digest, selected sources lookup cert.steps, rules⟩
    target cert limit ok
  have sub := selected_subset sources lookup cert.steps
  refine ⟨goal, ?_⟩
  intro i step hi
  obtain ⟨just, sound⟩ := trace i step hi
  refine ⟨?_, consequence_mono (seed_subset sub) sound⟩
  cases step with
  | leaf => exact sub just
  | derive =>
    obtain ⟨r, hr, name, nodup, vars, legal, body⟩ := just
    exact ⟨r, hr, name, nodup, vars, assignment_mono (seed_subset sub) rules legal, body⟩

/-- A valid fact in the wrong document or graph cannot stand in for the
requested source, even if a bad index points at a valid row. -/
theorem indexed_offsets :
    let q : Quad := ⟨none, ⟨.iri "urn:x", "urn:p", .resource (.iri "urn:y")⟩⟩
    let rows := #[("B", q), ("A", {q with graph := some (.iri "urn:g")}), ("A", q)]
    let test (offset : Option Nat) := checkIndexed "input" [] rows (fun _ _ => offset) q
      ⟨"input", [.leaf "A" q]⟩ 1
    test (some 2) = .accepted ∧ test (some 0) = .invalid ∧ test (some 1) = .invalid ∧
    test (some 3) = .invalid ∧ test none = .invalid := by decide

end RDF.Replay
