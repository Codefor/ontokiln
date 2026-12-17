import src.query.ConstructRead
import src.engine.BudgetDeliveryProof

/-! Q2. One fresh-template invocation after an accepted prefix. The template
expander is Lean. The charge decision and overlay builder are extracted Rust.
A name transport relates each run to the same reference graph. -/
open Aeneas Aeneas.Std ontokiln.engine ontokiln_pack.v4 ontokiln_reasoner.v4
open scoped Aeneas
open PackMatching.Source
open RDF RDF.Algebra RDF.Derived RDF.Image Lifecycle
open DatasetRoute DatasetRoute.Extra DerivedBudget

namespace TemplateDelivery

variable {S : Type} {api : DerivedFacts S Triple} {view : S → List Triple}
    {r f n : U64} {s : S} {prior visible : List Triple}

def process (api : DerivedFacts S Triple) (r f : U64) (s : S) (n : U64)
    (q : Fresh.Plan) (xs : Bag) := do
  let actual := construct q.scope q.templates xs
  let out ← batch api r f actual s n []
  .ok (actual,out)

/-- Keep the real state for the next query and also compare with reference
names. The same bijection must work for the full stream, state and output. -/
def Renamed (view : S → List Triple) (r f : U64) (scope : String)
    (prior visible expected actual : List Triple) (out : Option (S × U64 × List Triple)) : Prop :=
  BatchResult view r f (prior ++ actual) visible out ∧
  ∃ a b : Nat → Nat, Function.LeftInverse b a ∧ Function.LeftInverse a b ∧
    prior.map (Fresh.triple scope a) = prior ∧ (actual.map (Fresh.triple scope a)).Perm expected ∧
    (∀ base, Fresh.priorFree scope base →
      ((distinct (base ++ (prior ++ actual))).map (Fresh.triple scope a)).Perm
        (distinct (base ++ (prior ++ expected)))) ∧
    match out with
    | none => ¬Fits r f (prior ++ expected)
    | some (t,i,more) =>
      Prefix (fun x => (view x).map (Fresh.triple scope a)) r f (prior ++ expected) t i
        (visible ++ more.map (Fresh.triple scope a))

theorem process_exact (law : SetLaw api view) (h : Prefix view r f prior s n visible)
    (q : Fresh.Plan) (free : Fresh.priorFree q.scope prior) (d : Data)
    (clean : Fresh.Available q.scope q.templates (Fresh.solutions q d))
    {xs : Bag} (p : xs.Perm (Fresh.solutions q d)) :
    process api r f s n q xs ⦃ result =>
      Renamed view r f q.scope prior visible (Fresh.facts q d) result.1 result.2 ⦄ := by
  let actual := construct q.scope q.templates xs
  unfold process
  apply Aeneas.Std.WP.spec_bind (batch_exact law h (List.Perm.refl actual))
  intro out done
  rw [Aeneas.Std.WP.spec_ok]
  have ok : Fresh.Available q.scope q.templates xs :=
    ⟨clean.1,fun row m => clean.2 row (p.subset m)⟩
  obtain ⟨a,b,l,right,rename⟩ := Fresh.construct_perm ok p
  let u := Fresh.triple q.scope a
  have inj : Function.Injective u := (Fresh.inverse l q.scope).injective
  have fixed : prior.map u = prior := Fresh.keep_prior free a
  have total : ((prior ++ actual).map u).Perm (prior ++ Fresh.facts q d) := by
    rw [List.map_append, fixed]
    exact rename.append_left _
  refine ⟨done,a,b,l,right,Fresh.keep_prior free a,rename,?_,?_⟩
  · intro base fresh
    have fixedBase : base.map u = base := Fresh.keep_prior fresh a
    rw [← Fresh.distinct_map inj, List.map_append, fixedBase]
    exact distinct_perm (total.append_left base)
  have eq := distinct_perm total
  rw [Fresh.distinct_map inj] at eq
  have card := eq.length_eq
  have length := total.length_eq
  rw [List.length_map] at card length
  have fit : Fits r f (prior ++ actual) ↔ Fits r f (prior ++ Fresh.facts q d) := by
    simp only [Fits,card,length]
  have send (ys) (e : Enumeration (prior ++ actual) ys) :
      Enumeration (prior ++ Fresh.facts q d) (ys.map u) :=
    (enumeration_iff _ _).mpr ((((enumeration_iff _ _).mp e).map u).trans eq)
  cases out with
  | none => exact mt fit.mpr done
  | some val =>
    obtain ⟨t,i,more⟩ := val
    obtain ⟨fits,count,seen,emitted⟩ := done
    refine ⟨fit.mp fits, count.trans length, send _ seen, ?_⟩
    have kept : visible.map u = visible :=
      Fresh.keep_prior (s := q.scope) (fun x m => free x (h.emitted.2.2 m)) a
    have transfer := send _ emitted
    rw [List.map_append, kept] at transfer
    exact transfer

/-- Supply the actual identifiers to subsequent queries. The comparison
with the common reference uses observe_answers below. -/
def Delivered (p : PackV4) (tab : Tables) (input : List Occurrence) (closed : List Quad)
    (v : matching_kernel.View) (view : S → List Triple) (r f : U64) (q : Fresh.Plan)
    (prior visible actual : List Triple) (out : Option (S × U64 × List Triple)) : Prop :=
  Renamed view r f q.scope prior visible (Fresh.facts q (snapshotData input closed v prior)) actual out ∧
  match out with
  | none => True
  | some (_,_,more) =>
    Supplies p tab v (visible ++ more) (snapshotData input closed v (prior ++ actual))

private theorem finish {p tab input closed v q actual out}
    (connected : Routed.Connected p tab input closed)
    (h : Renamed view r f (Fresh.Plan.scope q) prior visible
      (Fresh.facts q (snapshotData input closed v prior)) actual out) :
    Delivered p tab input closed v view r f q prior visible actual out := by
  refine ⟨h,?_⟩
  cases out with
  | none => trivial
  | some val =>
    obtain ⟨t,i,more⟩ := val
    have charge : Prefix view r f (prior ++ actual) t i (visible ++ more) := h.1
    change Supplies p tab v (visible ++ more) (snapshotData input closed v (prior ++ actual))
    exact supply connected v charge.emitted

/-- Both engines can start from different enumerations and set states
representing the same already accepted occurrences. -/
theorem fresh_answers {parse input closed original loaded}
    (delivered : RoutedAnswers parse input closed original loaded)
    (accepted : matching.PackV4.index_integrity original = .ok .Valid)
    (law : SetLaw api view) {t : S} {other : List Triple}
    (left : Prefix view r f prior s n visible) (right : Prefix view r f prior t n other)
    (v : matching_kernel.View) (q : Fresh.Plan) (free : Fresh.priorFree q.scope prior)
    (clean : Fresh.Available q.scope q.templates (Fresh.solutions q (snapshotData input closed v prior))) :
    (do let pair ← (do
          let x ← Dynamic.evaluate original (tables parse original) v visible q.patterns q.initial q.columns q.unique
          let y ← Dynamic.evaluate loaded (tables parse loaded) v other q.patterns q.initial q.columns q.unique
          .ok (x,y))
        let a ← process api r f s n q pair.1
        let b ← process api r f t n q pair.2
        .ok (a,b)) ⦃ result =>
      Delivered original (tables parse original) input closed v view r f q prior visible result.1.1 result.1.2 ∧
      Delivered loaded (tables parse loaded) input closed v view r f q prior other result.2.1 result.2.2 ⦄ := by
  have mem (x : Triple) : x ∈ visible ↔ x ∈ prior :=
    ⟨fun m => left.emitted.2.2 m,fun m => left.emitted.2.1 m⟩
  have same (x : Triple) : x ∈ visible ↔ x ∈ other :=
    (mem x).trans ⟨fun m => right.emitted.2.1 m,fun m => right.emitted.2.2 m⟩
  have reference : (Fresh.solutions q (snapshotData input closed v visible)).Perm
      (Fresh.solutions q (snapshotData input closed v prior)) := by
    refine answers_perm (d := snapshotData input closed v visible)
      (e := snapshotData input closed v prior) ?_ (.refl _) _ _ _ _
    apply (List.perm_ext_iff_of_nodup (distinct_nodup _) (distinct_nodup _)).mpr
    intro x
    simp [mem]
  apply Aeneas.Std.WP.spec_bind ((delivered.1.1 accepted).2 v visible other same
    q.patterns q.initial q.columns q.unique)
  intro pair result
  apply Aeneas.Std.WP.spec_bind (process_exact law left q free _ clean (result.1.trans reference))
  intro a first
  apply Aeneas.Std.WP.spec_bind (process_exact law right q free _ clean (result.2.1.trans reference))
  intro b second
  rw [Aeneas.Std.WP.spec_ok]
  obtain ⟨before,after⟩ := delivered.2 accepted
  exact ⟨finish before first, finish after second⟩

/-- Choose one correspondence before the overlay is enumerated or the
next query is known. It works for every complete enumeration and every BGP.
The same constants and initial rows can be used when fixed by this map. -/
theorem observe_answers {p tab input closed v q actual more}
    (done : Delivered p tab input closed v view r f q prior visible actual (some (s,n,more)))
    (base : Fresh.priorFree q.scope (unionGraph (input.map Prod.snd) closed (PackMatching.RdfRows.view (decodeView v))))
    (named : Fresh.namedFree q.scope (snapshotData input closed v []).named) :
    ∃ a b : Nat → Nat, Function.LeftInverse b a ∧ Function.LeftInverse a b ∧
      prior.map (Fresh.triple q.scope a) = prior ∧
      ∀ {D E T : Type} (terms : overlay.Terms D Term E) (dict : D)
        (ops : overlay.Rows T Term) (member : T → CodedRow → Prop),
        Overlay.TermLaw (api := terms) dict (Input.lookup tab) →
        Overlay.SetLaw (rows := ops) member →
        ∀ fits : (visible ++ more).length ≤ Usize.max,
        overlay.build terms ops dict (Input.source (visible ++ more) fits) ⦃ bag =>
          ∀ items, Input.Visits member bag items →
          ∃ order, Enumeration (visible ++ more) order ∧ items = order.map (triple tab) ∧
            ∀ ps initial cols unique,
              Dynamic.evaluate p tab v order ps initial cols unique ⦃ out =>
                let expected := Fresh.facts q (snapshotData input closed v prior)
                let d := snapshotData input closed v (prior ++ expected)
                (out.map (Fresh.row q.scope a)).Perm
                  (select (bgp d (ps.map (Fresh.pattern q.scope a))
                    (initial.map (Fresh.row q.scope a))) cols unique) ⦄ ⦄ := by
  obtain ⟨⟨_,a,b,l,rt,fixed,_,graph,_⟩,supplyRun⟩ := done
  refine ⟨a,b,l,rt,fixed,?_⟩
  intro D E T terms dict ops member tl sl fits
  change Supplies p tab v (visible ++ more) (snapshotData input closed v (prior ++ actual)) at supplyRun
  apply Aeneas.Std.WP.spec_mono (supplyRun terms dict ops member tl sl fits)
  intro bag h items visits
  obtain ⟨order,enum,eq,run⟩ := h.2 items visits
  refine ⟨order,enum,eq,?_⟩
  intro ps initial cols unique
  apply Aeneas.Std.WP.spec_mono (run ps initial cols unique)
  intro out ans
  apply List.Perm.trans (ans.map (Fresh.row q.scope a))
  exact Fresh.observe l q.scope (d := snapshotData input closed v (prior ++ actual))
    (e := snapshotData input closed v (prior ++ Fresh.facts q (snapshotData input closed v prior)))
    (graph _ base) (List.Perm.of_eq (Fresh.keep_named named a)) ps initial cols unique

end TemplateDelivery
