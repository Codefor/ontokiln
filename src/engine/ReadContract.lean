import src.engine.Product
import src.engine.Control

/-! Relations between public calls. Reference functions operate on parsed RDF.
No physical plan, JSON decoder, or production callback is an axiom here. -/
namespace RDF.Product
open Reference Image Algebra Validation ProductControl

/-- Direct metadata may depend on an explicit type in a different document.
Matching occurs before materialization and after document-local blank scoping. -/
def typedMetadata (docs : List Occurrence) (pred : String) (classTerm : Term) :=
  distinct (docs.filter fun row =>
    row.2.triple.predicate == pred && docs.any fun t =>
      t.2.triple == ⟨row.2.triple.subject, "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", classTerm⟩)

theorem type_selection (docs : List Occurrence) (pred : String) (c : Term) (row : Occurrence) :
    row ∈ typedMetadata docs pred c ↔ row ∈ docs ∧ row.2.triple.predicate = pred ∧
    ∃ t ∈ docs, t.2.triple =
      ⟨row.2.triple.subject, "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", c⟩ := by
  simp [typedMetadata, List.any_eq_true]

/-- Caller-supplied VALUES are data. Decode UNDEF as absence and preserve
duplicate rows before applying the bound basic graph pattern. -/
theorem table_iff (cols : List String) (table : List (List (Option Term))) (out : Bag) :
    values cols table = some out ↔ cols.Nodup ∧
      (∀ r ∈ table, r.length = cols.length) ∧
      out = table.map (fun r => (cols.zip r).filterMap (fun (x, v) => v.map (x, ·))) := by
  simp [values, guard, List.all_eq_true]
  split <;> simp [failure] <;> grind

/-- A binding used on the right of LATERAL is local to the particular left
solution. Only projected columns are visible, including with DISTINCT. -/
theorem lateral_projection (xs : Bag) (right : Row → Bag) (cols : List String)
    (unique : Bool) (row : Row) :
    row ∈ select (lateral xs right) cols unique ↔
      ∃ l ∈ xs, ∃ r ∈ right l, compatible l r = true ∧
        cols.filterMap (fun x => ((merge l r).lookup x).map (x, ·)) = row := by
  cases unique <;> simp [select, project, lateral, pairs, and_assoc] <;> grind

/-- Only the final query sees the temporary union. Even for an empty answer
the whole chain has to fit both budgets. -/
def chain (rows : Engine) (v : View) (assets : List Derived.Asset)
    (bounds : Derived.Limits) (run : Data → Bag) :=
  (Derived.request (seed rows) (allFacts rows) v assets bounds).map run

theorem chain_iff (rows : Engine) (v : View) (assets : List Derived.Asset)
    (bounds : Derived.Limits) (run : Data → Bag) (out : Bag) :
    chain rows v assets bounds run = some out ↔
      assets.length ≤ 32 ∧ ∃ extra,
        Derived.steps (seed rows) (allFacts rows) v [] assets = some extra ∧
        extra.length ≤ bounds.rows ∧ (distinct extra).length ≤ bounds.facts ∧
        run (data (seed rows) (allFacts rows) v extra) = out := by
  simp only [chain, Option.map_eq_some_iff, Derived.request_exact]
  constructor
  · rintro ⟨_, ⟨limit, extra, h, r, f, rfl⟩, ans⟩
    exact ⟨limit, extra, h, r, f, ans⟩
  · rintro ⟨limit, extra, h, r, f, ans⟩
    exact ⟨_, ⟨limit, extra, h, r, f, rfl⟩, ans⟩

/-- Read-only observers of named graphs cannot distinguish a completed
overlay from the original request. A failed asset cannot produce an answer. -/
theorem named_read (rows : Engine) (v : View) (assets : List Derived.Asset)
    (bounds : Derived.Limits) (observe : List (Resource × Triple) → Bag)
    (out : Bag) (ok : chain rows v assets bounds (fun d => observe d.named) = some out) :
    out = query rows v (fun d => observe d.named) := by
  obtain ⟨d, h, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact congrArg observe (Derived.isolation _ _ _ _ _ _ h).1

theorem controlled_chain (rows : Engine) (v : View) (assets : List Derived.Asset)
    (bounds : Derived.Limits) (run : Data → Bag) (limits : Limits) (trace : List Demand)
    (out : Bag) :
    forAnalysis (publish limits trace
      ((chain rows v assets bounds run).map ProductControl.Answer.select)) =
        some (.select out) ↔
    chain rows v assets bounds run = some out ∧ Allowed limits trace ∧
      ∀ n, limits.rows = some n → out.length ≤ n := by
  simp [analysis_iff, Fits]

/-- Coverage and violations from successful jobs must survive aggregation.
An execution failure anywhere, even after an earlier violation, aborts it. -/
private theorem map_fails {α β : Type} (xs : List α) (f : α → Option β) :
    xs.mapM f = none ↔ ∃ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases h : f x <;> cases g : xs.mapM f <;> simp [h, ← ih, g]

private theorem map_member {α β : Type} (xs : List α) (f : α → Option β)
    (ys : List β) (ok : xs.mapM f = some ys) (y : β) :
    y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp at ok
    simp [ok]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases h : f x <;> cases g : xs.mapM f <;> simp [h, g] at ok
    subst ys
    simp [h, ih _ g, eq_comm]

def visitJob (g : Graph) (focus : Option Term) (job : Job) := do
  let ns ← foci g job.targets focus
  let rows ← ns.mapM (job.visit g)
  return ((job.shape, ns), rows.flatten)

theorem report_failure (g : Graph) (jobs : List Job) (focus : Option Term) :
    report g jobs focus = none ↔ ∃ j ∈ jobs,
      foci g j.targets focus = none ∨
        ∃ ns, foci g j.targets focus = some ns ∧ ∃ n ∈ ns, j.visit g n = none := by
  have fail : report g jobs focus = none ↔ jobs.mapM (visitJob g focus) = none := by
    change ((jobs.mapM (visitJob g focus)).bind _) = none ↔ _
    cases jobs.mapM (visitJob g focus) <;> simp
  rw [fail, map_fails]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  unfold visitJob
  cases h : foci g j.targets focus with
  | none => simp
  | some ns =>
    simp only [← map_fails]
    cases he : ns.mapM (j.visit g) <;> simp [he]

theorem report_success (g : Graph) (jobs : List Job) (focus : Option Term)
    (out : Report) (ok : report g jobs focus = some out) :
    out.violations.Nodup ∧
    (∀ pair, pair ∈ out.coverage ↔ ∃ j ∈ jobs, ∃ vs, visitJob g focus j = some (pair, vs)) ∧
    (∀ v, v ∈ out.violations ↔ ∃ j ∈ jobs, ∃ result,
      visitJob g focus j = some result ∧ v ∈ result.2) := by
  change ((jobs.mapM (visitJob g focus)).bind _) = some out at ok
  cases e : jobs.mapM (visitJob g focus) with
  | none =>
    simp [e] at ok
  | some groups =>
    have mem := map_member jobs _ groups e
    simp [e] at ok
    subst out
    refine ⟨distinct_nodup _, ?_, ?_⟩
    · intro pair
      simp only [List.mem_map, mem]
      constructor
      · rintro ⟨⟨_, vs⟩, ⟨j, hj, h⟩, rfl⟩
        exact ⟨j, hj, vs, h⟩
      · rintro ⟨j, hj, vs, h⟩
        exact ⟨(pair, vs), ⟨j, hj, h⟩, rfl⟩
    · intro v
      simp only [mem_distinct, List.mem_flatMap, mem]
      grind

/-- Match the typed SPO, then attribute the specific physical quad.
A similarly printed literal or a copy in another graph is insufficient. -/
theorem provenance (ctx : Replay.Context) (rows : Engine) (ok : CorrectImage ctx rows)
    (t : Triple) (f : Fact) (d : String) :
    (f ∈ rows.filter (fun x => x.quad.triple == t) ∧ d ∈ f.origins) ↔
    f ∈ rows ∧ f.quad.triple = t ∧ (d, f.quad) ∈ ctx.sources := by
  simp only [List.mem_filter, beq_iff_eq, and_assoc]
  exact and_congr_right fun h => and_congr_right fun _ => (ok.2.2 f h).2.2 d

end RDF.Product
