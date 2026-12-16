import src.query.ConstructChain
import src.engine.DerivedChainProof

/-! E2 / Q2. The Rust loop receives an indexed BGP reader and a Lean
template expander. Its extracted budget decision operates on the original
names, never on a renamed graph or a precomputed trace. -/
open Aeneas Aeneas.Std ontokiln.engine ontokiln_pack.v4 ontokiln_reasoner.v4
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
open RDF RDF.Algebra RDF.Derived RDF.Image Lifecycle
open DatasetRoute DatasetRoute.Extra DerivedBudget

namespace ConstructChain

variable {S : Type} {api : DerivedFacts S Triple} {view : S → List Triple}
    {p : PackV4} {tab : Tables} {input : List Occurrence} {closed : List Quad}
    {v : matching_kernel.View} {base : Data} {r f : U64}

def source (input : List Occurrence) (closed : List Quad) (v : matching_kernel.View) : Data :=
  let w := PackMatching.RdfRows.view (PackMatching.Source.decodeView v)
  ⟨unionGraph (input.map Prod.snd) closed w, (data (input.map Prod.snd) closed w).named⟩

def Reads (p : PackV4) (tab : Tables) (v : matching_kernel.View) (base : Data) : Prop :=
  ∀ prior visible, Enumeration prior visible → ∀ q : Fresh.Plan,
    Dynamic.evaluate p tab v visible q.patterns q.initial q.columns q.unique ⦃ result =>
      result.Perm (Fresh.solutions q (Fresh.overlay base prior)) ⦄

private theorem both {parse original loaded}
    (delivered : RoutedAnswers parse input closed original loaded)
    (accepted : matching.PackV4.index_integrity original = .ok .Valid)
    (v : matching_kernel.View) :
    Reads original (tables parse original) v (source input closed v) ∧
    Reads loaded (tables parse loaded) v (source input closed v) := by
  have pair (prior visible : List Triple) (e : Enumeration prior visible) (q : Fresh.Plan) :=
    DerivedRead.split_reads ((delivered.1.1 accepted).2 v prior visible
      (fun _ => ⟨fun m => e.2.1 m,fun m => e.2.2 m⟩) q.patterns q.initial q.columns q.unique)
  constructor
  · intro prior visible e q
    have read := (DerivedRead.split_reads ((delivered.1.1 accepted).2 v visible visible
      (fun _ => Iff.rfl) q.patterns q.initial q.columns q.unique)).1
    apply Aeneas.Std.WP.spec_mono read
    intro result h
    apply h.trans
    refine answers_perm (d := snapshotData input closed v visible)
      (e := snapshotData input closed v prior) ?_ (.refl _) _ _ _ _
    have mem (x : Triple) : x ∈ visible ↔ x ∈ prior := ⟨fun h => e.2.2 h,fun h => e.2.1 h⟩
    apply (List.perm_ext_iff_of_nodup (distinct_nodup _) (distinct_nodup _)).mpr
    intro x
    simp [mem]
  · intro prior visible e q
    exact (pair prior visible e q).2

noncomputable def pass (api : DerivedFacts S Triple) (r f : U64)
    (p : PackV4) (tab : Tables) (v : matching_kernel.View) :
    isolation.Pass (S × U64) Fresh.Plan Triple Unit where
  run := fun state q visible => do
    let rows ← Dynamic.evaluate p tab v visible.val q.patterns q.initial q.columns q.unique
    let charged ← batch api r f (construct q.scope q.templates rows) state.1 state.2 []
    match charged with
    | none => .ok (.Err (),state)
    | some (s,n,more) =>
      if h : more.length ≤ Usize.max then .ok (.Ok (Vec.from more h),(s,n))
      else .fail .panic
  extend := fun a b =>
    if h : (a.val ++ b.val).length ≤ Usize.max then
      .ok (Vec.from (a.val ++ b.val) h)
    else .fail .panic

def Complete (base : Data) (r f : U64) (scopes : List String) (expected : List Triple) :
    DerivedChain.Reply → Prop
  | .Err _ => ¬ Fits r f expected
  | .Ok out => Fits r f expected ∧ ∃ (actual : List Triple) (ms : List Fresh.Move),
      ms.map Fresh.Move.scope = scopes ∧ Fresh.Aligned base [] ms actual expected ∧
      Enumeration actual out.val

private theorem fit {qs ms actual prior} (a : Fresh.Aligned base qs ms actual prior) :
    Fits r f actual ↔ Fits r f prior := by
  obtain ⟨x,y⟩ := Fresh.counts a
  simp only [Fits,x,y]

private theorem prefix_fits (base : Data) (prior : List Triple) (qs : List Fresh.Plan)
    (ok : Fits r f (Fresh.run base prior qs)) : Fits r f prior := by
  induction qs generalizing prior with
  | nil => exact ok
  | cons q qs ih =>
    rw [Fresh.run] at ok
    have later := ih _ ok
    refine ⟨Nat.le_trans (by simp) later.1, Nat.le_trans
      ((distinct_nodup prior).length_le_of_subset ?_) later.2⟩
    intro x m
    simp [(mem_distinct x prior).mp m]

private theorem loop (law : SetLaw api view) (reads : Reads p tab v base)
    (r f : U64) (space : f.val ≤ Usize.max) (queries : Slice Fresh.Plan)
    (s : S) (n : U64) (acc : Vec Triple) (i : Usize) (actual prior : List Triple)
    (ms : List Fresh.Move) (h : Prefix view r f actual s n acc.val)
    (safe : Fresh.Scoped base prior (queries.val.drop i.val))
    (a : Fresh.Aligned base (queries.val.drop i.val) ms actual prior) :
    isolation.derive_loop (pass api r f p tab v) queries (s,n) acc i ⦃ reply =>
      Complete base r f (((queries.val.drop i.val).map Fresh.Plan.scope).reverse ++
        ms.map Fresh.Move.scope) (Fresh.run base prior (queries.val.drop i.val)) reply ⦄ := by
  rw [isolation.derive_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < queries.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside] at safe a ⊢
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec queries i inside)
    intro q got
    rw [← got] at safe a ⊢
    simp only [pass, Vec.deref, Slice.from_val, Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (reads actual acc.val h.emitted q)
    intro rows same
    obtain ⟨m,scope,next⟩ := Fresh.advance safe a same
    let emitted := construct q.scope q.templates rows
    let expected := prior ++ Fresh.facts q (Fresh.overlay base prior)
    let rest := queries.val.drop (i.val + 1)
    let names := (rest.map Fresh.Plan.scope).reverse ++ (m :: ms).map Fresh.Move.scope
    have rename : ((q :: rest).map Fresh.Plan.scope).reverse ++ ms.map Fresh.Move.scope = names := by
      simp [names,scope]
    rw [Fresh.run,rename]
    apply Aeneas.Std.WP.spec_bind (batch_exact law h (List.Perm.refl emitted))
    rintro (_ | ⟨t,j,more⟩) outcome
    · simp only [Aeneas.Std.bind_ok]
      change Result.ok (core.result.Result.Err ()) ⦃ reply =>
        Complete base r f names (Fresh.run base expected rest) reply ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact fun fits => outcome ((fit next).mpr (prefix_fits base expected rest fits))
    · change Prefix view r f (actual ++ emitted) t j (acc.val ++ more) at outcome
      have enough := ((enumeration_iff _ _).mp outcome.emitted).length_eq.trans_le
        (outcome.fits.2.trans space)
      have part : more.length ≤ Usize.max := by rw [List.length_append] at enough; omega
      simp only [part, ↓reduceDIte, Aeneas.Std.bind_ok]
      change (do
        let longer ← (pass api r f p tab v).extend acc (Vec.from more part)
        let k ← i + 1#usize
        isolation.derive_loop (pass api r f p tab v) queries (t,j) longer k) ⦃ reply =>
          Complete base r f names (Fresh.run base expected rest) reply ⦄
      have ext : (pass api r f p tab v).extend acc (Vec.from more part) =
          .ok (Vec.from _ enough) := by simp only [pass, Vec.from_val, enough, ↓reduceDIte]
      rw [ext, Aeneas.Std.bind_ok]
      step as ⟨k,advanced⟩
      dsimp only [names,rest]
      rw [← advanced] at safe next ⊢
      exact loop law reads r f space queries t j (Vec.from _ enough) k _ expected (m :: ms)
        (by simpa only [Vec.from_val] using outcome) (Fresh.later safe) next
  · have done : queries.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le done] at a ⊢
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨(fit a).mp h.fits, actual, ms, rfl, a, h.emitted⟩
termination_by queries.val.length - i.val
decreasing_by scalar_decr_tac


/-- The success witness records exactly one move per invocation. Neither
the statement nor the initial state demands a successful reference run. -/
theorem derive_exact (law : SetLaw api view) (reads : Reads p tab v base)
    (r f : U64) (space : f.val ≤ Usize.max) (queries : Slice Fresh.Plan)
    (safe : Fresh.Scoped base [] queries.val) (s : S) (empty : view s = []) :
    isolation.derive (pass api r f p tab v) queries (s,0#u64) ⦃ reply =>
      Complete base r f (queries.val.map Fresh.Plan.scope).reverse
        (Fresh.run base [] queries.val) reply ⦄ := by
  have zero : (0#usize).val = 0 := by decide
  have start : Prefix view r f [] s 0#u64 (Vec.new Triple).val := by
    have nil : (Vec.new Triple).val = [] := rfl
    exact ⟨by simp [Fits, distinct], by decide, by simp [empty, Enumeration], by simp [nil, Enumeration]⟩
  have initial : Fresh.Aligned base (queries.val.drop (0#usize).val) [] [] [] :=
    ⟨by simp [Fresh.Stable], .nil⟩
  simpa only [isolation.derive,zero,List.drop_zero,List.map_nil,List.append_nil] using
    loop law reads r f space queries s 0#u64 (Vec.new Triple) 0#usize [] [] [] start
      (by simpa only [zero,List.drop_zero] using safe) initial

/-- Choose the entire mapping before building or enumerating the final
overlay, and before receiving the final patterns, bindings or projection. -/
def Observed (p : PackV4) (tab : Tables) (v : matching_kernel.View) (supplied : List Triple)
    (ms : List Fresh.Move) (d : Data) : Prop :=
  ∀ {D E T : Type} (terms : overlay.Terms D Term E) (dict : D)
    (ops : overlay.Rows T Term) (member : T → CodedRow → Prop),
    Overlay.TermLaw (api := terms) dict (Input.lookup tab) →
    Overlay.SetLaw (rows := ops) member →
    ∀ fits : supplied.length ≤ Usize.max,
    overlay.build terms ops dict (Input.source supplied fits) ⦃ bag =>
      Input.Visits member bag ((distinct supplied).map (triple tab)) ∧
      ∀ items, Input.Visits member bag items →
      ∃ order, Enumeration supplied order ∧ items = order.map (triple tab) ∧
        ∀ ps initial cols unique,
          Dynamic.evaluate p tab v order ps initial cols unique ⦃ out =>
            (out.map (Fresh.carry Fresh.row ms)).Perm
              (select (bgp d (ps.map (Fresh.carry Fresh.pattern ms))
                (initial.map (Fresh.carry Fresh.row ms))) cols unique) ⦄ ⦄

private theorem observe {ms actual prior supplied}
    (connected : Routed.Connected p tab input closed)
    (a : Fresh.Aligned (source input closed v) [] ms actual prior)
    (e : Enumeration actual supplied) :
    Observed p tab v supplied ms (snapshotData input closed v prior) := by
  intro D E T terms dict ops member tl sl fits
  apply Aeneas.Std.WP.spec_mono (supply connected v e terms dict ops member tl sl fits)
  intro bag h
  refine ⟨h.1,?_⟩
  intro items visits
  obtain ⟨order,enum,eq,read⟩ := h.2 items visits
  refine ⟨order,enum,eq,?_⟩
  intro ps initial cols unique
  apply Aeneas.Std.WP.spec_mono (read ps initial cols unique)
  intro out ans
  exact (ans.map _).trans (Fresh.read_aligned a ps initial cols unique)

def expected (input : List Occurrence) (closed : List Quad) (v : matching_kernel.View)
    (qs : List Fresh.Plan) (r f : U64) :=
  RDF.Derived.request (input.map Prod.snd) closed (PackMatching.RdfRows.view (PackMatching.Source.decodeView v))
    (qs.map Fresh.stage) (limits r f)

def Answer (p : PackV4) (tab : Tables) (v : matching_kernel.View)
    (qs : List Fresh.Plan) (answer : Option Data) : DerivedChain.Reply → Prop
  | .Err _ => answer = none
  | .Ok out => ∃ (d : Data) (ms : List Fresh.Move), answer = some d ∧
      ms.map Fresh.Move.scope = (qs.map Fresh.Plan.scope).reverse ∧
      out.val.length ≤ Usize.max ∧ Observed p tab v out.val ms d

theorem answer_exact (law : SetLaw api view) (reads : Reads p tab v (source input closed v))
    (connected : Routed.Connected p tab input closed)
    (r f : U64) (space : f.val ≤ Usize.max) (queries : Slice Fresh.Plan)
    (admitted : queries.val.length ≤ 32) (safe : Fresh.Scoped (source input closed v) [] queries.val)
    (s : S) (empty : view s = []) :
    isolation.derive (pass api r f p tab v) queries (s,0#u64) ⦃ reply =>
      Answer p tab v queries.val (expected input closed v queries.val r f) reply ⦄ := by
  apply Aeneas.Std.WP.spec_mono (derive_exact law reads r f space queries safe s empty)
  have size : ¬ (queries.val.map Fresh.stage).length > 32 := by simpa using Nat.not_lt.mpr admitted
  unfold expected RDF.Derived.request
  rw [ite_eq_right size,Fresh.as_steps]
  simp only [Option.bind_some]
  intro reply done
  cases reply with
  | Err => exact ite_eq_right done
  | Ok out =>
    obtain ⟨ok,actual,ms,names,a,e⟩ := done
    have length := ((enumeration_iff _ _).mp e).length_eq.trans_le
      (((fit a).mpr ok).2.trans space)
    exact ⟨_, ms, ite_eq_left ok, names, length, observe connected a e⟩

/-- Both production loops independently implement the same admitted request.
Their scope permutations may differ. No equality of blank labels is assumed. -/
theorem construct_answers {parse original loaded}
    (delivered : RoutedAnswers parse input closed original loaded)
    (accepted : matching.PackV4.index_integrity original = .ok .Valid)
    (law : SetLaw api view) (s : S) (empty : view s = [])
    (r f : U64) (space : f.val ≤ Usize.max) (v : matching_kernel.View)
    (queries : Slice Fresh.Plan) (admitted : queries.val.length ≤ 32)
    (safe : Fresh.Scoped (source input closed v) [] queries.val) :
    (do let first ← isolation.derive
          (pass api r f original (tables parse original) v) queries (s,0#u64)
        let second ← isolation.derive
          (pass api r f loaded (tables parse loaded) v) queries (s,0#u64)
        .ok (first,second)) ⦃ pair =>
      let result := expected input closed v queries.val r f
      Answer original (tables parse original) v queries.val result pair.1 ∧
      Answer loaded (tables parse loaded) v queries.val result pair.2 ⦄ := by
  obtain ⟨a,b⟩ := both delivered accepted v
  obtain ⟨before,after⟩ := delivered.2 accepted
  apply Aeneas.Std.WP.spec_bind (answer_exact law a before r f space queries admitted safe s empty)
  intro left l
  apply Aeneas.Std.WP.spec_bind (answer_exact law b after r f space queries admitted safe s empty)
  intro right h
  rw [Aeneas.Std.WP.spec_ok]
  exact ⟨l,h⟩

end ConstructChain
