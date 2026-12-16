import src.query.MixedChain
import src.engine.ConstructChainProof

/-! E2 / Q2. Mixed parsed assets drive the extracted Rust derive loop.
The indexed read sees only the current overlay. Lean supplies projection
and template expansion. A malformed SELECT and a budget rejection are both
terminal; the order of diagnostics inside a bag is not specified. -/
open Aeneas Aeneas.Std ontokiln.engine ontokiln_pack.v4 ontokiln_reasoner.v4
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
open RDF RDF.Algebra RDF.Derived RDF.Image Lifecycle
open DatasetRoute DatasetRoute.Extra DerivedBudget ConstructChain

namespace MixedChain

variable {S : Type} {api : DerivedFacts S Triple} {view : S → List Triple}
    {p : PackV4} {tab : Tables} {input : List Occurrence} {closed : List Quad}
    {v : matching_kernel.View} {base : Data} {r f : U64}

noncomputable def pass (api : DerivedFacts S Triple) (r f : U64)
    (p : PackV4) (tab : Tables) (v : matching_kernel.View) :
    isolation.Pass (S × U64) Mixed.Stage Triple Unit where
  run := fun state q visible => do
    let plan := Mixed.reader q
    let rows ← Dynamic.evaluate p tab v visible.val plan.patterns plan.initial plan.columns plan.unique
    match Mixed.emit q rows with
    | none => .ok (.Err (),state)
    | some triples =>
      let charged ← batch api r f triples state.1 state.2 []
      match charged with
      | none => .ok (.Err (),state)
      | some (s,n,more) =>
        if h : more.length ≤ Usize.max then .ok (.Ok (Vec.from more h),(s,n))
        else .fail .panic
  extend := fun a b =>
    if h : (a.val ++ b.val).length ≤ Usize.max then
      .ok (Vec.from (a.val ++ b.val) h)
    else .fail .panic

def names (qs : List Mixed.Stage) := ((Mixed.plans qs).map Fresh.Plan.scope).reverse

def Complete (base : Data) (r f : U64) (scopes : List String) (rows : Option (List Triple)) :
    DerivedChain.Reply → Prop
  | .Err _ => ∀ xs, rows = some xs → ¬ Fits r f xs
  | .Ok out => ∃ xs, rows = some xs ∧ ConstructChain.Complete base r f scopes xs (.Ok out)

private theorem prefix_fits {prior xs : List Triple} {qs : List Mixed.Stage}
    (success : Mixed.run base Mixed.canonical prior qs = some xs) (fits : Fits r f xs) :
    Fits r f prior := by
  induction qs generalizing prior with
  | nil => cases success; exact fits
  | cons q qs ih =>
    simp only [Mixed.run,Option.bind_eq_bind,Option.bind_eq_some_iff] at success
    obtain ⟨more,_,next⟩ := success
    have later := ih (prior := prior ++ more) next
    refine ⟨Nat.le_trans (by simp) later.1, Nat.le_trans
      ((distinct_nodup prior).length_le_of_subset ?_) later.2⟩
    intro x m
    simp [(mem_distinct x prior).mp m]

private theorem loop (law : SetLaw api view) (reads : Reads p tab v base)
    (r f : U64) (space : f.val ≤ Usize.max) (queries : Slice Mixed.Stage)
    (s : S) (n : U64) (acc : Vec Triple) (i : Usize) (actual prior : List Triple)
    (ms : List Fresh.Move) (h : Prefix view r f actual s n acc.val)
    (safe : Mixed.Safe base prior (queries.val.drop i.val))
    (a : Mixed.Aligned base (queries.val.drop i.val) ms actual prior) :
    isolation.derive_loop (pass api r f p tab v) queries (s,n) acc i ⦃ reply =>
      Complete base r f (names (queries.val.drop i.val) ++ ms.map Fresh.Move.scope)
        (Mixed.run base Mixed.canonical prior (queries.val.drop i.val)) reply ⦄ := by
  rw [isolation.derive_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < queries.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside] at safe a ⊢
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec queries i inside)
    intro q got
    rw [← got] at safe a ⊢
    simp only [pass, Vec.deref, Slice.from_val, Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (reads actual acc.val h.emitted (Mixed.reader q))
    intro rows same
    have step := Mixed.advance safe a same
    rw [Mixed.run]
    unfold Mixed.reference at step
    generalize Mixed.emit q rows = x at step ⊢
    generalize Mixed.emit q (Mixed.canonical q (Fresh.overlay base prior)) = y at step ⊢
    cases step with
    | none => simp [Complete]
    | @some emitted want valid =>
      obtain ⟨later,extra,scopes,next⟩ := valid
      let rest := queries.val.drop (i.val + 1)
      let history := extra ++ ms
      let expected := Mixed.run base Mixed.canonical (prior ++ want) rest
      have rename : names (q :: rest) ++ ms.map Fresh.Move.scope =
          names rest ++ history.map Fresh.Move.scope := by
        cases q <;> simp [names,history,scopes,Mixed.plans]
      rw [rename]
      simp only [Option.bind_eq_bind, Option.bind_some, Aeneas.Std.bind_assoc]
      apply Aeneas.Std.WP.spec_bind (batch_exact law h (List.Perm.refl emitted))
      rintro (_ | ⟨t,j,more⟩) outcome
      · simp only [Aeneas.Std.bind_ok]
        change Result.ok (core.result.Result.Err ()) ⦃ reply =>
          Complete base r f (names rest ++ history.map Fresh.Move.scope) expected reply ⦄
        rw [Aeneas.Std.WP.spec_ok]
        exact fun _ success fits => outcome ((fit next.1).mpr (prefix_fits success fits))
      · change Prefix view r f (actual ++ emitted) t j (acc.val ++ more) at outcome
        have enough := ((enumeration_iff _ _).mp outcome.emitted).length_eq.trans_le
          (outcome.fits.2.trans space)
        have part : more.length ≤ Usize.max := by rw [List.length_append] at enough; omega
        simp only [part, ↓reduceDIte, Aeneas.Std.bind_ok]
        change (do
          let longer ← (pass api r f p tab v).extend acc (Vec.from more part)
          let k ← i + 1#usize
          isolation.derive_loop (pass api r f p tab v) queries (t,j) longer k) ⦃ reply =>
            Complete base r f (names rest ++ history.map Fresh.Move.scope) expected reply ⦄
        have ext : (pass api r f p tab v).extend acc (Vec.from more part) =
            .ok (Vec.from _ enough) := by simp only [pass, Vec.from_val, enough, ↓reduceDIte]
        rw [ext,Aeneas.Std.bind_ok]
        step as ⟨k,advanced⟩
        dsimp only [expected,rest]
        rw [← advanced] at later next ⊢
        exact loop law reads r f space queries t j (Vec.from _ enough) k _ _ history
          (by simpa only [Vec.from_val] using outcome) later next
  · have done : queries.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le done] at a ⊢
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨prior,rfl,(fit a.1).mp h.fits,actual,ms,rfl,a.1,h.emitted⟩
termination_by queries.val.length - i.val
decreasing_by scalar_decr_tac

theorem derive_exact (law : SetLaw api view) (reads : Reads p tab v base)
    (r f : U64) (space : f.val ≤ Usize.max) (queries : Slice Mixed.Stage)
    (safe : Mixed.Safe base [] queries.val) (s : S) (empty : view s = []) :
    isolation.derive (pass api r f p tab v) queries (s,0#u64) ⦃ reply =>
      Complete base r f (names queries.val)
        (Mixed.run base Mixed.canonical [] queries.val) reply ⦄ := by
  have zero : (0#usize).val = 0 := by decide
  have start : Prefix view r f [] s 0#u64 (Vec.new Triple).val := by
    have nil : (Vec.new Triple).val = [] := rfl
    exact ⟨by simp [Fits, distinct], by decide, by simp [empty, Enumeration], by simp [nil, Enumeration]⟩
  have initial : Mixed.Aligned base (queries.val.drop (0#usize).val) [] [] [] :=
    ⟨⟨by simp [Fresh.Stable], .nil⟩,by simp⟩
  simpa only [isolation.derive,zero,List.drop_zero,List.map_nil,List.append_nil] using
    loop law reads r f space queries s 0#u64 (Vec.new Triple) 0#usize [] [] [] start
      (by simpa only [zero,List.drop_zero] using safe) initial

def expected (input : List Occurrence) (closed : List Quad) (v : matching_kernel.View)
    (qs : List Mixed.Stage) (r f : U64) :=
  RDF.Derived.request (input.map Prod.snd) closed (PackMatching.RdfRows.view (PackMatching.Source.decodeView v))
    (qs.map Mixed.reference) (limits r f)

theorem answer_exact (law : SetLaw api view) (reads : Reads p tab v (source input closed v))
    (connected : Routed.Connected p tab input closed)
    (r f : U64) (space : f.val ≤ Usize.max) (queries : Slice Mixed.Stage)
    (admitted : queries.val.length ≤ 32) (safe : Mixed.Safe (source input closed v) [] queries.val)
    (s : S) (empty : view s = []) :
    isolation.derive (pass api r f p tab v) queries (s,0#u64) ⦃ reply =>
      Answer p tab v (Mixed.plans queries.val) (expected input closed v queries.val r f) reply ⦄ := by
  apply Aeneas.Std.WP.spec_mono (derive_exact law reads r f space queries safe s empty)
  have size : ¬ (queries.val.map Mixed.reference).length > 32 := by simpa using Nat.not_lt.mpr admitted
  unfold expected RDF.Derived.request
  rw [ite_eq_right size,Mixed.as_steps]
  intro reply done
  cases reply with
  | Err =>
    unfold Answer
    generalize eq : Mixed.run _ _ _ _ = result
    cases result with
    | none => rfl
    | some xs =>
      simp only [Option.bind_some]
      exact ite_eq_right (done xs eq)
  | Ok out =>
    obtain ⟨xs,made,ok,actual,ms,scopes,a,e⟩ := done
    have length := ((enumeration_iff _ _).mp e).length_eq.trans_le
      (((fit a).mpr ok).2.trans space)
    refine ⟨_,ms,?_,scopes,length,ConstructChain.observe connected a e⟩
    unfold source at made
    rw [made,Option.bind_some]
    exact ite_eq_left ok

/-- Both production loops independently implement the same admitted request.
Their scope permutations may differ. No equality of blank labels is assumed. -/
theorem mixed_answers {parse original loaded}
    (delivered : RoutedAnswers parse input closed original loaded)
    (accepted : matching.PackV4.index_integrity original = .ok .Valid)
    (law : SetLaw api view) (s : S) (empty : view s = [])
    (r f : U64) (space : f.val ≤ Usize.max) (v : matching_kernel.View)
    (queries : Slice Mixed.Stage) (admitted : queries.val.length ≤ 32)
    (safe : Mixed.Safe (source input closed v) [] queries.val) :
    (do let first ← isolation.derive
          (pass api r f original (tables parse original) v) queries (s,0#u64)
        let second ← isolation.derive
          (pass api r f loaded (tables parse loaded) v) queries (s,0#u64)
        .ok (first,second)) ⦃ pair =>
      let result := expected input closed v queries.val r f
      Answer original (tables parse original) v (Mixed.plans queries.val) result pair.1 ∧
      Answer loaded (tables parse loaded) v (Mixed.plans queries.val) result pair.2 ⦄ := by
  obtain ⟨a,b⟩ := both delivered accepted v
  obtain ⟨before,after⟩ := delivered.2 accepted
  apply Aeneas.Std.WP.spec_bind (answer_exact law a before r f space queries admitted safe s empty)
  intro left l
  apply Aeneas.Std.WP.spec_bind (answer_exact law b after r f space queries admitted safe s empty)
  intro right h
  rw [Aeneas.Std.WP.spec_ok]
  exact ⟨l,h⟩

end MixedChain
