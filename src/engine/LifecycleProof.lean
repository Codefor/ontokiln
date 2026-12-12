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

open Lean in
run_cmd do
  for a in ← Lean.collectAxioms ``trusted_build do
    unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "trusted_build uses unexpected axiom {a}"

end Lifecycle
