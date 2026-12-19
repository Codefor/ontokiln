import src.engine.Reference
import src.engine.RdfAnswers
import examples.Derivation

/-! Observable contracts at the parsed RDF boundary. Input is always the
complete NEW document list and NEW program, never a delta. No pack IDs,
scheduler, index order, cache or implementation of dependency analysis here. -/
namespace RDF.Product
open Reference Image Datalog Algebra

/-- A successful image must have exactly one row per justified physical quad,
with precisely the new assertion bit and documents, including repeated sources. -/
def CorrectImage (ctx : Replay.Context) (rows : Engine) : Prop :=
  (allFacts rows).Nodup ∧
  (∀ q, q ∈ allFacts rows ↔ consequence (Replay.seed ctx) ctx.rules q) ∧
  (∀ f ∈ rows, (f.asserted = true ↔ f.quad ∈ Replay.seed ctx) ∧
    f.origins.Nodup ∧ ∀ d, d ∈ f.origins ↔ (d, f.quad) ∈ ctx.sources)

def full (ctx : Replay.Context) := Reference.build ctx.sources ctx.rules

theorem build_correct (ctx : Replay.Context) (rows : Engine) (ok : full ctx = some rows) :
    CorrectImage ctx rows := by
  obtain ⟨facts, good, rfl⟩ := Option.map_eq_some_iff.mp ok
  have spec := (build_exact _ _ _ good).2
  have eq : allFacts (snapshot ctx.sources facts) = quads (Replay.seed ctx) facts .closure := by
    simp [allFacts, snapshot, List.map_map, Function.comp_def, Replay.seed]
  refine ⟨eq ▸ ?_, ?_, ?_⟩
  · exact (quads_exact _ _ _).1
  · intro q
    rw [eq, (quads_exact _ _ _).2]
    change (q ∈ Replay.seed ctx ∨ q ∈ facts) ↔ _
    rw [spec]
    exact ⟨fun h => h.elim (fun hx _ m => m.1 q hx) id, Or.inr⟩
  · intro f hf
    obtain ⟨_, bit, origins⟩ := (snapshot_exact _ _ _).mp hf
    rw [bit, origins, decide_eq_true_eq]
    exact ⟨Iff.rfl, sources_exact _ _⟩

theorem build_rejected (ctx : Replay.Context) :
    full ctx = none ↔ valid ctx.rules = false ∨ BadHead (Replay.seed ctx) ctx.rules := by
  simp [full, Reference.build, rejection_exact, Replay.seed]

/-- A document is already scoped at the parser boundary. An absent document
represents a failed read, parse, or digest check, never an empty graph. -/
abbrev Document := Option (List Occurrence)

def prepare (docs : List Document) := (docs.mapM id).map List.flatten

theorem prepared_equivalent (frozen more : List Document) (rs : List Rule) :
    (do
      let first ← prepare frozen
      let rest ← prepare more
      Reference.build (first ++ rest) rs) =
    (prepare (frozen ++ more)).bind (fun docs => Reference.build docs rs) := by
  unfold prepare
  rw [List.mapM_append]
  cases frozen.mapM id <;> cases more.mapM id <;> simp

/-- Observing a delivered logical image does not require rule execution. -/
theorem delivered (ctx : Replay.Context) (rows : Engine) (ok : full ctx = some rows)
    (tab : Tables) (cover : Covers tab rows) :
    ∃ loaded, deliver tab rows = some loaded ∧ CorrectImage ctx loaded ∧
      ∀ {α : Type} (observe : Engine → α), observe loaded = observe rows := by
  exact ⟨rows, roundtrip tab rows cover, build_correct ctx rows ok, fun _ => rfl⟩

/-- Independent evidence must justify the requested fact in the current
input. Check each earlier step as well, and bind the conclusion to the image. -/
theorem verified_fact (ctx : Replay.Context) (rows : Engine) (ok : CorrectImage ctx rows)
    (target : Quad) (cert : Replay.Certificate) (limit : Nat)
    (pass : Replay.check ctx target cert limit = .accepted) :
    cert.digest = ctx.digest ∧ cert.steps.length ≤ limit ∧ target ∈ allFacts rows ∧
    ∀ i step, cert.steps[i]? = some step →
      Replay.Justified ctx cert.steps i step ∧ Replay.result step ∈ allFacts rows := by
  obtain ⟨_, digest, _, _, bound⟩ := Replay.accepted_scope _ _ _ _ pass
  refine ⟨digest.symm, bound, (ok.2.1 _).mpr (Replay.accepted_entails _ _ _ _ pass), ?_⟩
  intro i step h
  obtain ⟨justified, entails⟩ := (Replay.accepted_trace _ _ _ _ pass).2 i step h
  exact ⟨justified, (ok.2.1 _).mpr entails⟩

/-- Correctness criterion for any reuse policy. Old provenance, term IDs and
the previous rule set do not confer authority to retain a fact. -/
def Safe (ctx : Replay.Context) (reuse : List Quad) : Prop :=
  ∀ q ∈ reuse, consequence (Replay.seed ctx) ctx.rules q

def ground (ctx : Replay.Context) :=
  instances (domain (Replay.seed ctx) ctx.rules) ctx.rules

def resume (ctx : Replay.Context) (reuse : List Quad) :=
  Rules.evaluate (Replay.seed ctx ++ reuse) (clauses (ground ctx))

/-- Necessary AND sufficient, including after a deletion or a rule change.
This is about the induced closure; ill-formed programs are rejected below. -/
theorem reuse_iff (ctx : Replay.Context) (reuse : List Quad) :
    (resume ctx reuse).Perm (resume ctx []) ↔ Safe ctx reuse := by
  have fresh (q : Quad) : q ∈ resume ctx [] ↔ consequence (Replay.seed ctx) ctx.rules q := by
    simpa only [resume, ground, List.append_nil] using closure_exact (Replay.seed ctx) ctx.rules q
  constructor
  · intro perm q member
    rw [← fresh, ← perm.mem_iff, resume, (Rules.evaluate_exact _ _).2]
    exact fun _ m => m.1 q (List.mem_append_right _ member)
  · intro safe
    apply Rules.equivalent
    intro m
    simp only [List.append_nil]
    constructor
    · exact fun h => ⟨fun q mem => h.1 q (List.mem_append_left _ mem), h.2⟩
    · intro h
      refine ⟨fun q member => ?_, h.2⟩
      exact (List.mem_append.mp member).elim (h.1 q)
        (fun old => safe q old m ((models_exact _ _ _).mp h))

/-- One sufficient way to discharge Safe, without assuming any old result. -/
theorem replay_safe (ctx : Replay.Context) (reuse : List Quad)
    (evidence : ∀ q ∈ reuse, ∃ c n, Replay.check ctx q c n = .accepted) :
    Safe ctx reuse := by
  intro q h
  obtain ⟨c, n, ok⟩ := evidence q h
  exact Replay.accepted_entails ctx q c n ok

def rebuild (ctx : Replay.Context) (reuse : List Quad) : Option Engine :=
  let facts := resume ctx reuse
  if valid ctx.rules && !violation (ground ctx) facts then
    some (snapshot ctx.sources facts) else none

theorem rebuild_equivalent (ctx : Replay.Context) (reuse : List Quad) (safe : Safe ctx reuse) :
    Option.Rel List.Perm (rebuild ctx reuse) (full ctx) := by
  have perm := (reuse_iff ctx reuse).mpr safe
  have same : violation (ground ctx) (resume ctx reuse) = violation (ground ctx) (resume ctx []) := by
    apply Bool.eq_iff_iff.mpr
    simp only [violation, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem, perm.mem_iff]
  have fresh : full ctx = rebuild ctx [] := by
    simp [full, Reference.build, Datalog.build, rebuild, resume, ground, Replay.seed]
  rw [fresh, rebuild, rebuild, same]
  split
  · apply Option.Rel.some
    apply List.Perm.map
    exact Algebra.distinct_perm ((List.Perm.refl _).append perm)
  · exact Option.Rel.none

/-- Any two paths that deliver the same facts (including provenance) give
identical default and named graph answers, even with initial bindings. -/
theorem same_reads (a b : Engine) (same : a.Perm b) (v : View)
    (ps : List Pattern) (initial : Bag) (cols : List String) (unique : Bool)
    (s : Resource) (p : String) (minimum : Nat) :
    let plan := fun d => select (bgp d ps initial) cols unique
    (query a v plan).Perm (query b v plan) ∧
    ask (query a v plan) = ask (query b v plan) ∧
    Answers.conforms (unionGraph (seed a) (allFacts a) .closure) s p minimum =
      Answers.conforms (unionGraph (seed b) (allFacts b) .closure) s p minimum := by
  have explicit : (seed a).Perm (seed b) := (same.filter _).map _
  have facts : (allFacts a).Perm (allFacts b) := same.map _
  have preserve (view : View) := Answers.preservation _ _ _ _
    (fun _ => explicit.mem_iff) (fun _ => facts.mem_iff) view s p minimum
  have physical : (quads (seed a) (allFacts a) v).Perm (quads (seed b) (allFacts b) v) := by
    apply (List.perm_ext_iff_of_nodup (quads_exact _ _ _).1 (quads_exact _ _ _).1).mpr
    intro q
    rw [(quads_exact _ _ _).2, (quads_exact _ _ _).2]
    cases v <;> simp only [visible, dataset, explicit.mem_iff, facts.mem_iff]
  intro plan
  have bag : (query a v plan).Perm (query b v plan) :=
    answers_perm (distinct_perm ((preserve v).1.append_right [])) (physical.filterMap _)
      ps initial cols unique
  exact ⟨bag, by rw [ask, ask, bag.isEmpty_eq], (preserve .closure).2.2⟩

/-- Compose reuse, publication and delivery. Compare a rebuilt AND reloaded
engine with direct full compilation. Any changed provenance is observable. -/
theorem rebuild_delivery (ctx : Replay.Context) (reuse : List Quad) (safe : Safe ctx reuse) :
    (rebuild ctx reuse = none ↔ full ctx = none) ∧
    ∀ a b, rebuild ctx reuse = some a → full ctx = some b →
      ∀ tab, Covers tab a → ∃ restored, deliver tab a = some restored ∧ restored.Perm b ∧
        ∀ v ps initial cols unique s p minimum,
          let plan := fun d => select (bgp d ps initial) cols unique
          (query restored v plan).Perm (query b v plan) ∧
          ask (query restored v plan) = ask (query b v plan) ∧
          Answers.conforms (unionGraph (seed restored) (allFacts restored) .closure) s p minimum =
          Answers.conforms (unionGraph (seed b) (allFacts b) .closure) s p minimum := by
  have rel := rebuild_equivalent ctx reuse safe
  constructor
  · generalize rebuild ctx reuse = x, full ctx = y at rel ⊢
    cases rel <;> simp
  intro a b ha hb tab cover
  rw [ha, hb] at rel
  cases rel with
  | some perm => exact ⟨a, roundtrip _ _ cover, perm, same_reads a b perm⟩

/-- Logical contents compared by verify_rebuild. Metadata includes the full
document table and semantic identity. No statement about filesystem bytes. -/
structure ImageKey where
  metadata : List UInt8
  dictionary : List String
  rows : Engine
  deriving DecidableEq

def verifyFull (x y : ImageKey) : Bool :=
  decide (x.metadata = y.metadata ∧ x.dictionary = y.dictionary ∧ x.rows.length = y.rows.length) &&
  (List.range x.rows.length).all fun i => decide (x.rows[i]? = y.rows[i]?)

theorem verify_full_iff (x y : ImageKey) :
    verifyFull x y = true ↔ ∀ {α : Type} (observe : ImageKey → α), observe x = observe y := by
  simp only [verifyFull, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hm, hd, hl⟩, entries⟩
    have rows : x.rows = y.rows := by
      apply List.ext_getElem hl
      intro i hx hy
      have atIndex := entries i hx
      rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy] at atIndex
      exact Option.some.inj atIndex
    have eq : x = y := by cases x; cases y; simp_all
    rw [eq]
    intro _ _; rfl
  · intro all
    have eq : x = y := all id
    simp [eq]

end RDF.Product
