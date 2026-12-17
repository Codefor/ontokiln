import src.engine.ChargeProof
import src.engine.IndexedDeliveryProof

/-! Q2 / E1. Both engines receive the same accepted overlay. They may use
different set orders. The reference data includes all asset occurrences,
including facts that were already present in the Pack. -/
open Aeneas Aeneas.Std ontokiln_pack.v4 ontokiln_reasoner.v4
open scoped Aeneas
open RDF.Algebra RDF.Image RDF.Derived PackMatching PackMatching.Source
open DatasetRoute DatasetRoute.Extra

namespace Lifecycle

/-- The exact overlay emitted by the visitor feeds the actual builder.
All complete enumerations determine the same bag of final bindings. -/
def Supplies (p : PackV4) (tab : Tables) (v : matching_kernel.View)
    (supplied : List RDF.Triple) (expected : Data) : Prop :=
  ∀ {D E S : Type} (api : overlay.Terms D RDF.Term E) (dict : D)
    (ops : overlay.Rows S RDF.Term) (member : S → CodedRow → Prop),
    Overlay.TermLaw (api := api) dict (Input.lookup tab) →
    Overlay.SetLaw (rows := ops) member →
    ∀ fits : supplied.length ≤ Usize.max,
    overlay.build api ops dict (Input.source supplied fits) ⦃ bag =>
      Input.Visits member bag ((RDF.distinct supplied).map (triple tab)) ∧
      ∀ items, Input.Visits member bag items →
      ∃ order, Enumeration supplied order ∧ items = order.map (triple tab) ∧
        ∀ ps initial cols unique,
          Dynamic.evaluate p tab v order ps initial cols unique ⦃ out =>
            out.Perm (select (bgp expected ps initial) cols unique) ⦄ ⦄

theorem supply {p tab input closed} (connected : Routed.Connected p tab input closed)
    (v : matching_kernel.View) {rows supplied} (e : Enumeration rows supplied) :
    Supplies p tab v supplied (snapshotData input closed v rows) := by
  intro D E S api dict ops member tl sl fits
  apply Aeneas.Std.WP.spec_mono (connected api dict ops member tl sl supplied fits)
  intro bag h
  refine ⟨h.1, ?_⟩
  intro items visit
  obtain ⟨order, enum, eq, _, run⟩ := h.2 items visit
  refine ⟨order,enum,eq,?_⟩
  intro ps initial cols unique
  have same (x : RDF.Triple) : x ∈ supplied ↔ x ∈ rows :=
    ⟨fun h => e.2.2 h, fun h => e.2.1 h⟩
  have plain : (snapshotData input closed v supplied).graph.Perm
      (snapshotData input closed v rows).graph := by
    apply (List.perm_ext_iff_of_nodup (RDF.distinct_nodup _) (RDF.distinct_nodup _)).mpr
    intro t
    simp [same]
  apply Aeneas.Std.WP.spec_mono (run v ps initial cols unique)
  intro result answers
  exact answers.trans (answers_perm plain (.refl _) ps initial cols unique)

/-- Apply to the RoutedAnswers produced by routed_delivery. Only a successful
charge stream supplies an overlay. Actual evaluator rows are a premise. -/
theorem budgeted_answers {parse input closed original loaded}
    (delivered : RoutedAnswers parse input closed original loaded)
    (accepted : matching.PackV4.index_integrity original = .ok .Valid)
    {S : Type} {api : ontokiln.engine.DerivedFacts S RDF.Triple} {view : S → List RDF.Triple}
    (law : DerivedBudget.SetLaw api view) (s : S) (empty : view s = [])
    (r f : U64) (v : matching_kernel.View) (assets : List Asset)
    (admitted : assets.length ≤ 32) (rows visits : List RDF.Triple)
    (produced : steps (input.map Prod.snd) closed (RdfRows.view (decodeView v)) [] assets = some rows)
    (trace : visits.Perm rows) :
    DerivedBudget.consume api r f visits s 0#u64 [] ⦃ result =>
      let answer := RDF.Derived.request (input.map Prod.snd) closed (RdfRows.view (decodeView v))
        assets (DerivedBudget.limits r f)
      match result with
      | none => answer = none
      | some out => ∃ expected, answer = some expected ∧ Enumeration rows out ∧
          Supplies original (tables parse original) v out expected ∧
          Supplies loaded (tables parse loaded) v out expected ⦄ := by
  apply Aeneas.Std.WP.spec_mono
    (DerivedBudget.request_result law s empty r f _ _ _ assets admitted rows visits produced trace)
  intro result h
  cases result with
  | none => exact h
  | some out =>
    obtain ⟨before, after⟩ := delivered.2 accepted
    exact ⟨_, h.2, h.1, supply before v h.1, supply after v h.1⟩

end Lifecycle
