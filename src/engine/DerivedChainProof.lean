import src.engine.DerivedReadProof
import src.engine.IsolationProof

/-! E2 / E1. Instantiate the extracted Rust loop with a Lean callback which
runs the indexed BGP reader and the extracted Rust budget decision. Failures
are compared by rejection, not by the first diagnostic of a reordered bag. -/
open Aeneas Aeneas.Std ontokiln.engine ontokiln_pack.v4
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
open RDF RDF.Algebra RDF.Derived RDF.Image Lifecycle
open DatasetRoute DatasetRoute.Extra DerivedBudget

namespace DerivedChain

variable {S : Type} {api : DerivedFacts S Triple} {view : S → List Triple}
    {p : PackV4} {tab : Tables} {input : List Occurrence} {closed : List Quad}
    {v : matching_kernel.View}

abbrev Reply := core.result.Result (Vec Triple) Unit

/-- No materialized list of results from future queries is available to the
callback. It receives just the slice passed by isolation.derive. -/
noncomputable def pass (api : DerivedFacts S Triple) (r f : U64)
    (p : PackV4) (tab : Tables) (v : matching_kernel.View) :
    isolation.Pass (S × U64) Query Triple Unit where
  run := fun state q visible => do
    let answer ← DerivedRead.read p tab v visible.val q
    match answer with
    | none => .ok (.Err (), state)
    | some rows =>
      let batchResult ← batch api r f rows state.1 state.2 []
      match batchResult with
      | none => .ok (.Err (), state)
      | some (s,n,more) =>
        if h : more.length ≤ Usize.max then
          .ok (.Ok (Vec.from more h), (s,n))
        else .fail .panic
  extend := fun a b =>
    if h : (a.val ++ b.val).length ≤ Usize.max then
      .ok (Vec.from (a.val ++ b.val) h)
    else .fail .panic

def reference (input : List Occurrence) (closed : List Quad) (v : matching_kernel.View)
    (prior : List Triple) (qs : List Query) :=
  steps (input.map Prod.snd) closed (PackMatching.RdfRows.view (PackMatching.Source.decodeView v))
    prior (qs.map asset)

def Complete (r f : U64) (rows : Option (List Triple)) : Reply → Prop
  | .Err _ => ∀ xs, rows = some xs → ¬ Fits r f xs
  | .Ok out => ∃ xs, rows = some xs ∧ Fits r f xs ∧ Enumeration xs out.val

private theorem extends_prior {r f : U64} {prior xs : List Triple} {qs : List Query}
    (success : reference input closed v prior qs = some xs) (fits : Fits r f xs) :
    Fits r f prior := by
  induction qs generalizing prior with
  | nil =>
    simp [reference, steps] at success
    exact success.symm ▸ fits
  | cons q qs ih =>
    simp [reference, steps] at success
    rw [Option.bind_eq_some_iff] at success
    obtain ⟨rows,_,next⟩ := success
    have valid := ih (prior := prior ++ rows) next
    refine ⟨Nat.le_trans (by simp) valid.1, Nat.le_trans
      ((distinct_nodup prior).length_le_of_subset ?_) valid.2⟩
    intro x m
    simp [(mem_distinct x prior).mp m]

private theorem advance (q : Query) (prior rows : List Triple) (qs : List Query)
    (made : asset q (snapshotData input closed v prior) = some rows) :
    reference input closed v prior (q :: qs) = reference input closed v (prior ++ rows) qs := by
  unfold snapshotData at made
  simp [reference, steps, made]

private theorem capacity {r f n : U64} {s : S} {prior visible : List Triple}
    (space : f.val ≤ Usize.max) (h : Prefix view r f prior s n visible) :
    visible.length ≤ Usize.max :=
  ((enumeration_iff _ _).mp h.emitted).length_eq.trans_le (h.fits.2.trans space)

private theorem loop (law : SetLaw api view) (reads : DerivedRead.Reads p tab input closed v)
    (r f : U64) (space : f.val ≤ Usize.max) (queries : Slice Query)
    (s : S) (n : U64) (acc : Vec Triple) (i : Usize) (prior : List Triple)
    (h : Prefix view r f prior s n acc.val) :
    isolation.derive_loop (pass api r f p tab v) queries (s,n) acc i ⦃ reply =>
      Complete r f (reference input closed v prior (queries.val.drop i.val)) reply ⦄ := by
  rw [isolation.derive_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < queries.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec queries i inside)
    intro q got
    rw [← got]
    simp only [pass, Vec.deref, Slice.from_val, Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (reads prior acc.val h.emitted q)
    intro results same
    generalize made : asset q (snapshotData input closed v prior) = expected at same
    cases same with
    | none =>
      unfold snapshotData at made
      simp [Complete, reference, steps, made]
    | @some rows wanted perm =>
      rw [advance q prior wanted _ made]
      simp only [Aeneas.Std.bind_assoc]
      apply Aeneas.Std.WP.spec_bind (batch_exact law h perm)
      rintro (_ | ⟨t,j,more⟩) outcome
      · simp only [Aeneas.Std.bind_ok]
        change Result.ok (core.result.Result.Err ()) ⦃ reply => Complete r f
          (reference input closed v (prior ++ wanted) (queries.val.drop (i.val + 1))) reply ⦄
        rw [Aeneas.Std.WP.spec_ok]
        unfold Complete
        exact fun _ success fits => outcome (extends_prior success fits)
      · change Prefix view r f (prior ++ wanted) t j (acc.val ++ more) at outcome
        have enough := capacity space outcome
        have part : more.length ≤ Usize.max := by rw [List.length_append] at enough; omega
        simp only [part, ↓reduceDIte, Aeneas.Std.bind_ok]
        change (do
          let longer ← (pass api r f p tab v).extend acc (Vec.from more part)
          let k ← i + 1#usize
          isolation.derive_loop (pass api r f p tab v) queries (t,j) longer k) ⦃ reply =>
            Complete r f (reference input closed v (prior ++ wanted) (queries.val.drop (i.val + 1))) reply ⦄
        have ext : (pass api r f p tab v).extend acc (Vec.from more part) =
            .ok (Vec.from _ enough) := by simp only [pass, Vec.from_val, enough, ↓reduceDIte]
        rw [ext, Aeneas.Std.bind_ok]
        step as ⟨k, advanced⟩
        rw [← advanced]
        exact loop law reads r f space queries t j (Vec.from _ enough) k _ (by simpa only [Vec.from_val] using outcome)
  · have done : queries.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le done]
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨prior, by simp [reference, steps], h.fits, h.emitted⟩
termination_by queries.val.length - i.val
decreasing_by scalar_decr_tac

/-- Each accepted callback makes its entire delta visible to the following
queries. Failure of the current query or either budget yields no partial reply. -/
theorem derive_exact (law : SetLaw api view) (reads : DerivedRead.Reads p tab input closed v)
    (r f : U64) (space : f.val ≤ Usize.max) (queries : Slice Query)
    (s : S) (empty : view s = []) :
    isolation.derive (pass api r f p tab v) queries (s,0#u64) ⦃ reply =>
      Complete r f (reference input closed v [] queries.val) reply ⦄ := by
  have zero : (0#usize).val = 0 := by decide
  have start : Prefix view r f [] s 0#u64 (Vec.new Triple).val := by
    have nil : (Vec.new Triple).val = [] := rfl
    exact ⟨by simp [Fits, distinct], by decide, by simp [empty, Enumeration], by simp [nil, Enumeration]⟩
  simpa only [isolation.derive,zero,List.drop_zero] using
    loop law reads r f space queries s 0#u64 (Vec.new Triple) 0#usize [] start

def expected (input : List Occurrence) (closed : List Quad) (v : matching_kernel.View)
    (qs : List Query) (r f : U64) :=
  RDF.Derived.request (input.map Prod.snd) closed (PackMatching.RdfRows.view (PackMatching.Source.decodeView v))
    (qs.map asset) (limits r f)

/-- Acceptance and rejection must agree with the same independent request.
The successful reply is used directly as input to the final overlay builder. -/
def Answer (p : PackV4) (tab : Tables) (v : matching_kernel.View)
    (answer : Option Data) : Reply → Prop
  | .Err _ => answer = none
  | .Ok out => ∃ d, answer = some d ∧ Supplies p tab v out.val d

theorem answer_exact (law : SetLaw api view) (reads : DerivedRead.Reads p tab input closed v)
    (connected : Routed.Connected p tab input closed)
    (r f : U64) (space : f.val ≤ Usize.max) (queries : Slice Query)
    (admitted : queries.val.length ≤ 32) (s : S) (empty : view s = []) :
    isolation.derive (pass api r f p tab v) queries (s,0#u64) ⦃ reply =>
      Answer p tab v (expected input closed v queries.val r f) reply ⦄ := by
  apply Aeneas.Std.WP.spec_mono (derive_exact law reads r f space queries s empty)
  have size : ¬ (queries.val.map asset).length > 32 := by simpa using Nat.not_lt.mpr admitted
  unfold expected RDF.Derived.request
  rw [ite_eq_right size]
  intro reply done
  cases reply with
  | Err =>
    unfold Answer
    change (reference input closed v [] queries.val).bind _ = none
    cases h : reference input closed v [] queries.val with
    | none => rfl
    | some xs =>
      have no := done xs h
      simp only [Option.bind_some]
      exact ite_eq_right no
  | Ok out =>
    obtain ⟨rows,produced,fit,e⟩ := done
    refine ⟨_, ?_, supply connected v e⟩
    unfold reference at produced
    rw [produced]
    simp only [Option.bind_some]
    exact ite_eq_left fit

/-- Run each engine independently. No complete input trace, successful
evaluation, equal intermediate order or precomputed overlay is assumed. -/
theorem chain_answers {parse input closed original loaded}
    (delivered : RoutedAnswers parse input closed original loaded)
    (accepted : matching.PackV4.index_integrity original = .ok .Valid)
    (law : SetLaw api view) (s : S) (empty : view s = [])
    (r f : U64) (space : f.val ≤ Usize.max) (v : matching_kernel.View)
    (queries : Slice Query) (admitted : queries.val.length ≤ 32) :
    (do let first ← isolation.derive
          (pass api r f original (tables parse original) v) queries (s,0#u64)
        let second ← isolation.derive
          (pass api r f loaded (tables parse loaded) v) queries (s,0#u64)
        .ok (first,second)) ⦃ pair =>
      let answer := expected input closed v queries.val r f
      Answer original (tables parse original) v answer pair.1 ∧
      Answer loaded (tables parse loaded) v answer pair.2 ⦄ := by
  obtain ⟨a,b⟩ := DerivedRead.read_both delivered accepted v
  obtain ⟨before,after⟩ := delivered.2 accepted
  apply Aeneas.Std.WP.spec_bind (answer_exact law a before r f space queries admitted s empty)
  intro left l
  apply Aeneas.Std.WP.spec_bind (answer_exact law b after r f space queries admitted s empty)
  intro right h
  rw [Aeneas.Std.WP.spec_ok]
  exact ⟨l,h⟩

end DerivedChain
