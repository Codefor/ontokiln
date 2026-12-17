import crates.compiler.src.v4_materialize.Datalog
import crates.pack.src.v4.RdfImage
import src.query.Derived
import src.shacl.RdfValidation

/-! Composition on parsed data, before any choice of Pack-local IDs.
Observation of a delivered reference image does not re-evaluate rules. -/
namespace RDF.Reference
open Image Datalog

abbrev Engine := List Fact

def build (input : List Occurrence) (program : List Rule) : Option Engine :=
  (Datalog.build (input.map Prod.snd) program).map (snapshot input)

def seed (rows : Engine) := (rows.filter Fact.asserted).map Fact.quad
def allFacts (rows : Engine) := rows.map Fact.quad

def query (rows : Engine) (view : View) (op : Algebra.Data → Algebra.Bag) :=
  op (Algebra.data (seed rows) (allFacts rows) view)

def validate (rows : Engine) (ts : List Validation.Target) (focus : Option Term)
    (condition : Validation.Shape) :=
  Validation.conforms (unionGraph (seed rows) (allFacts rows) .closure) ts focus condition

def deliver (tab : Tables) (rows : Engine) :=
  (rows.map (store tab)).mapM (Image.read tab)

def meaning (input : List Occurrence) (rs : List Rule) : Dataset :=
  ⟨(· ∈ input.map Prod.snd), consequence (input.map Prod.snd) rs⟩

private theorem members (input : List Occurrence) (program : List Rule) (rows : Engine)
    (ok : build input program = some rows) (q : Quad) :
    (q ∈ seed rows ↔ q ∈ input.map Prod.snd) ∧
      (q ∈ allFacts rows ↔ consequence (input.map Prod.snd) program q) := by
  obtain ⟨closed, h, rfl⟩ := Option.map_eq_some_iff.mp ok
  have exactResult := (build_exact _ _ _ h).2 q
  have keep : q ∈ input.map Prod.snd → consequence (input.map Prod.snd) program q :=
    fun member _ model => model.1 q member
  constructor
  · simp only [seed, List.mem_map, List.mem_filter, snapshot_exact]
    constructor
    · rintro ⟨f, ⟨⟨_, bit, _⟩, yes⟩, rfl⟩
      exact of_decide_eq_true (bit.symm.trans yes)
    · intro hq
      exact ⟨⟨q, true, sources input q⟩, ⟨⟨.inl hq, by simp [hq], rfl⟩, rfl⟩, rfl⟩
  · rw [allFacts, List.mem_map]
    constructor
    · rintro ⟨f, hf, eq⟩
      subst q
      exact ((snapshot_exact _ _ _).mp hf).1.elim keep exactResult.mp
    · intro hq
      exact ⟨⟨q, decide (q ∈ input.map Prod.snd), sources input q⟩,
        (snapshot_exact _ _ _).mpr ⟨.inr (exactResult.mpr hq), rfl, rfl⟩, rfl⟩

theorem delivered_views (input : List Occurrence) (program : List Rule) (rows : Engine)
    (ok : build input program = some rows) (tab : Tables) (enough : Covers tab rows) :
    ∃ restored, deliver tab rows = some restored ∧ restored = rows ∧
      ∀ v t, t ∈ unionGraph (seed restored) (allFacts restored) v ↔
        defaultGraph (meaning input program) v t := by
  refine ⟨rows, roundtrip tab rows enough, rfl, fun v t => ?_⟩
  rw [(union_exact _ _ _).2]
  have h := members input program rows ok
  cases v <;> simp only [defaultGraph, visible, dataset, meaning, (h _).1, (h _).2]

theorem delivered_sources (input : List Occurrence) (program : List Rule) (rows : Engine)
    (ok : build input program = some rows) (tab : Tables) (enough : Covers tab rows)
    (restored : Engine) (loaded : deliver tab rows = some restored) (f : Fact) (hf : f ∈ restored)
    (doc : String) : doc ∈ f.origins ↔ (doc, f.quad) ∈ input := by
  have eq := Option.some.inj ((roundtrip tab rows enough).symm.trans loaded)
  subst restored
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [((snapshot_exact _ _ _).mp hf).2.2]
  exact (sources_exact _ _).2 doc

theorem delivered_quads (input : List Occurrence) (program : List Rule) (rows : Engine)
    (ok : build input program = some rows)
    (fits : (tablesFor rows).terms.length < defaultId) :
    ∃ restored, deliver (tablesFor rows) rows = some restored ∧
      ∀ v q, q ∈ quads (seed restored) (allFacts restored) v ↔
        visible (meaning input program) v q := by
  refine ⟨rows, roundtrip _ _ (tables_cover rows fits), fun v q => ?_⟩
  rw [(quads_exact _ _ _).2]
  have h := members input program rows ok q
  cases v <;> simp only [visible, dataset, meaning, h.1, h.2]

theorem delivered_answers (rows : Engine) (fits : (tablesFor rows).terms.length < defaultId)
    (v : View) (op : Algebra.Data → Algebra.Bag) (ts : List Validation.Target)
    (focus : Option Term) (test : Validation.Shape) :
    let loaded := deliver (tablesFor rows) rows
    loaded.map (fun restored => query restored v op) = some (query rows v op) ∧
    loaded.map (fun restored => validate restored ts focus test) =
      some (validate rows ts focus test) := by
  dsimp only [deliver]
  rw [roundtrip _ _ (tables_cover rows fits)]
  exact ⟨rfl, rfl⟩

end RDF.Reference
