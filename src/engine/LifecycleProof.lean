import crates.compiler.src.v4_materialize.RdfPlanProof
import crates.compiler.src.v4_materialize.RuleContractProof
import crates.pack.src.v4.CompileRowsProof
import crates.pack.src.v4.BodyProof
import src.engine.PublicationProof

/-!
The producer and consumer use different representations. The SCM handoff
equates bytes only. No hypothesis grants closure to the decoder or Engine.
-/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize ontokiln_pack.v4
open scoped Aeneas
open PackBody PackBody.Source
open ontokiln.engine.publication

namespace Lifecycle

theorem transport {p : List Program} {k : Slice U8} {seed xs ys : List Quad}
    (h : RuleSaturation.Least p k seed xs) (same : ∀ q, q ∈ ys ↔ q ∈ xs) :
    RuleSaturation.Least p k seed ys where
  seeds := fun q hq => (same q).mpr (h.seeds hq)
  closed := fun body inside q ready =>
    (same q).mpr (h.closed body (fun x hx => (same x).mp (inside x hx)) q ready)
  minimum := fun facts closed initial q hq => h.minimum facts closed initial q ((same q).mp hq)

open CompileRows in
theorem compact_members (xs : List Statement) (out : compile_rows.Columns)
    (compacted : CompileRows.Source.view out =
      (merge none (xs.map CompileRows.Source.row)).foldl (emit CompileRows.Source.canonical) empty)
    (q : Quad) : q ∈ out.quads.val ↔ q ∈ xs.map Statement.quad := by
  have projected := congrArg Columns.quads compacted
  have order := (layout CompileRows.Source.canonical (empty (Q := List U32))
    (merge none (xs.map CompileRows.Source.row))).1
  have same := projected.trans order
  have key := exact_union (fun r : Row (List U32) U32 => r.quad = q.val)
    (by intro a b eq; simp [combine, eq]) none (xs.map CompileRows.Source.row)
  have reflect : ∀ xs : List Quad, q ∈ xs ↔ q.val ∈ xs.map (·.val) := by
    intro qs
    rw [List.mem_map]
    exact ⟨fun h => ⟨q,h,rfl⟩, by
      rintro ⟨a, h, e⟩
      have eq : a = q := Aeneas.Std.Array.ext a q e
      exact eq ▸ h⟩
  rw [reflect, reflect]
  change out.quads.val.map (·.val) = [] ++ _ at same
  rw [same, List.nil_append, List.mem_map, key]
  simp [CompileRows.Source.row]

/-- All ten logical fields are observable at both Engine boundaries.
Reconstruction assumes the JSON and dictionary adapters preserve these
fields. The completion marker is required on the producer only. -/
def Saved (p : List Program) (k : Slice U8) (seed : List Quad) (f : body.Fields) : Prop :=
  ∀ {W R E P O S : Type} {writer : body.Writer W} {out : W → List U8}
    {reader : body.Reader R E} {rest : R → List U8}
    {gate : Reader O P E} {marked : P → Bool} {init : P → O} {err : E}
    (restore : Logical → P) (observe : O → Logical) (stats : S) (w : W),
    Publication.Source.Adapter gate marked init err →
    (∀ x, observe (init (restore x)) = x) →
    marked (restore (fields f)) = true →
    out w = [] → valid (fields f) → fits (fields f) →
    Writes writer v4Format out (encode v4Format (fields f)) → Reads reader v4Format rest →
    (∀ (r : R) (t q s l m : Usize), rest r = dataBytes v4Format (fields f) →
      t.val = f.offsets.val.length - 1 → q.val = f.quads.val.length →
      s.val = f.source_ids.val.length → l.val = f.strings.val.length →
      m.val = f.metadata.val.length → reader.check r t q s l m ⦃ u => u = .Ok () ⦄) →
    built gate (.Ok (restore (fields f), stats)) ⦃ b =>
      ∃ original, b = .Ok (original, stats) ∧ observe original = fields f ∧
      body.encode writer w f ⦃ z => ∀ input, rest input = out z →
        body.decode reader input ⦃ d => ∃ v, d.1 = .Ok v ∧ rest d.2 = [] ∧
          publish gate (.Ok (restore (decoded v))) ⦃ a =>
            ∃ loaded, a = .Ok loaded ∧ observe loaded = observe original ∧
              RuleSaturation.Least p k seed (observe loaded).quads ⦄ ⦄ ⦄ ⦄

theorem save_load {p k seed} (f : body.Fields)
    (h : RuleSaturation.Least p k seed f.quads.val) : Saved p k seed f := by
  intro W R E P O S writer out reader rest gate marked init err
    restore observe stats w adapter view flag empty valid fits write read checked
  apply Aeneas.Std.WP.spec_mono (Publication.Source.built_correct adapter (.Ok (restore (fields f), stats)))
  intro b ok
  simp [Publication.Source.result, Publication.expected, flag, Except.map] at ok
  cases b <;> simp at ok
  subst_vars
  refine ⟨_, rfl, view _, ?_⟩
  apply Aeneas.Std.WP.spec_mono (roundtrip f w empty valid fits write read checked)
  intro z encoded input unchanged
  apply Aeneas.Std.WP.spec_mono (encoded input unchanged)
  rintro d ⟨v, success, same, exhausted⟩
  refine ⟨v, success, exhausted, ?_⟩
  rw [same]
  apply Aeneas.Std.WP.spec_mono (Publication.Source.publish_correct adapter (.Ok (restore (fields f))))
  intro a published
  cases a <;> simp [Publication.Source.result, Publication.expected, flag] at published
  subst_vars
  exact ⟨_, rfl, rfl, by rw [view]; exact h⟩

theorem trusted_build {I F S P : Type} {api : frontier.FactSet F I}
    {members : F → RuleBinding.Source.Quad → Prop} {pending : I → List RuleBinding.Source.Quad}
    {m : relation.BucketStore S U32} {n : relation.BucketStore P RuleRelation.Pair}
    {one : S → U32 → List Nat} {two : P → RuleRelation.Pair → List Nat}
    (facts : RuleFrontier.FactsContract api members pending)
    (single : RuleRelation.StoreContract m one) (pair : RuleRelation.StoreContract n two)
    (program : Slice Program) (kinds : Slice U8) (initial : Slice RuleBinding.Source.Quad)
    (domain : List RuleBinding.Source.Quad) (capacity : domain.length ≤ Usize.max)
    (seedInside : initial.val ⊆ domain)
    (heads : ∀ q, RuleRound.Ready program.val kinds domain q → q ∈ domain) :
    saturation.checked api m n program kinds initial ⦃ r =>
      ∀ result, r = some result → result.1.status = .Done →
      ∀ {A : Type} {input : compile_rows.Input A} {items : A → List Statement},
      CompileRows.Source.Operations input items →
      ∀ (i : A) (c : compile_rows.Columns),
      ((items i).map Statement.quad).Perm (initial.val ++ result.1.inferred.val) →
      c.quads.val = [] → c.flags.val = [] → c.offsets.val = [] → c.ids.val = [] →
      (items i).length + 1 ≤ Usize.max →
      ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max →
      compile_rows.compact input i c ⦃ cols => ∀ f : body.Fields, f.quads.val = cols.quads.val →
        Saved program.val kinds initial.val f ⦄ ⦄ := by
  apply Aeneas.Std.WP.spec_mono
    (RuleContract.checked_correct facts single pair program kinds initial domain capacity seedInside heads)
  rintro _ checked result rfl done A input items ops i c order q flags offsets ids count room
  apply Aeneas.Std.WP.spec_mono (CompileRows.Source.compact_correct ops i c q flags offsets ids count room)
  intro cols compacted f assembled
  apply save_load
  apply transport (checked.2.least done)
  intro x
  rw [assembled, compact_members (items i) cols compacted]
  exact order.mem_iff

open RdfRefinement RdfRefinement.Plan RuleIR.Source in
/-- The same run supplies both the RDF success/error result and the
producer postcondition for Api.rdf_save_load. The sort, provenance and
field adapters are still explicit at the compaction boundary. -/
theorem rdf_build {E D : Type} {eq : slot_plan.Equality E String}
    {voc : rule_ir.Vocabulary D String} {dict : String → Option U32}
    {v : RdfRefinement.Vocabulary} {spell : Spell}
    {seed : List RDF.Quad} {rs : List RDF.Datalog.Rule}
    {I F S P : Type} {api : frontier.FactSet F I}
    {members : F → Row → Prop} {pending : I → List Row}
    {m : relation.BucketStore S U32} {n : relation.BucketStore P RuleRelation.Pair}
    {one : S → U32 → List Nat} {two : P → RuleRelation.Pair → List Nat}
    (facts : RuleFrontier.FactsContract api members pending)
    (single : RuleRelation.StoreContract m one) (pair : RuleRelation.StoreContract n two)
    (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy String)
    (terms : D) (law : DictionaryLaw (vocab := voc) terms dict) (keys : Keys v spell dict)
    (cover : ∀ t, some t ∈ RDF.Datalog.domain seed rs → t ∈ v.terms)
    (ok : RDF.Datalog.valid rs) (filtersFit : ∀ r ∈ rs, r.filters.length ≤ Usize.max)
    (rulesFit : rs.length ≤ Usize.max) (inputFit : seed.length ≤ Usize.max)
    (capacity : (closure seed rs).length ≤ Usize.max) :
    let initial := seed.map (RdfRefinement.encode v.code)
    each (compile cp eq voc terms spell) rs ⦃ ps =>
      Compiled v.code rs ps ∧ ∃ (hp : ps.length ≤ Usize.max) (hi : initial.length ≤ Usize.max),
      saturation.checked api m n (Slice.from ps hp) v.tags (Slice.from initial hi) ⦃ r =>
      (match r with
       | none => False
       | some result => Exact seed rs v.code initial result.1.status result.1.inferred.val) ∧
      ∀ result, r = some result → result.1.status = .Done →
      ∀ {A : Type} {input : compile_rows.Input A} {items : A → List Statement},
      CompileRows.Source.Operations input items →
      ∀ (i : A) (c : compile_rows.Columns),
      ((items i).map Statement.quad).Perm (initial ++ result.1.inferred.val) →
      c.quads.val = [] → c.flags.val = [] → c.offsets.val = [] → c.ids.val = [] →
      (items i).length + 1 ≤ Usize.max →
      ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max →
      compile_rows.compact input i c ⦃ cols => ∀ f : body.Fields, f.quads.val = cols.quads.val →
        Saved ps v.tags initial f ⦄ ⦄ ⦄ := by
  dsimp only
  apply Aeneas.Std.WP.spec_mono (compile_program same cp terms law keys cover ok filtersFit rulesFit)
  rintro ps ⟨hp, compiled⟩
  have hi : (seed.map (RdfRefinement.encode v.code)).length ≤ Usize.max := by simpa using inputFit
  refine ⟨compiled, hp, hi, ?_⟩
  have hc : Compiled v.code rs (Slice.from ps hp).val := by rw [Slice.from_val]; exact compiled
  have codec := v.codec _ cover
  have inside : (Slice.from _ hi).val ⊆ (closure seed rs).map (RdfRefinement.encode v.code) := by
    rw [Slice.from_val]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨q, (RDF.Datalog.closure_exact _ _ _).mpr
      ((RDF.Datalog.consequence_model seed rs).1 q hq), rfl⟩
  have result := Aeneas.Std.WP.spec_and
    (checked_exact facts single pair (Slice.from ps hp) v.tags (Slice.from _ hi) seed rs
      v.code ok codec hc (fun _ => by rw [Slice.from_val]) capacity)
    (trusted_build facts single pair (Slice.from ps hp) v.tags (Slice.from _ hi)
      _ (by rw [List.length_map]; exact capacity) inside (closed codec ok hc))
  simp only [Slice.from_val] at result
  exact result

open Lean in
run_cmd do
  for a in ← Lean.collectAxioms ``trusted_build do
    unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "trusted_build uses unexpected axiom {a}"

end Lifecycle
