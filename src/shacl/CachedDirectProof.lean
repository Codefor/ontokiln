import src.shacl.VisitReportProof
import src.shacl.BatchProof

/-! One direct SELECT per shape and focus. Replay the same bindings on
repeated keys, with no assumption that distinct visits emit distinct rows.
At positive depth, a work allowance of one visit per scheduled pair suffices. -/
open Aeneas Aeneas.Std ontokiln.shacl
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
open RDF RDF.Validation ShaclReport ShaclReport.Source ShaclBudget.Memo

namespace CachedDirect
abbrev Key := Term × Term
abbrev Cache := Store Term Violation

def errors : Errors Unit := ⟨(),(),()⟩

def resultFor (base : Batch.Base) (xs : Batch.Input) (k : Key) : Except Unit (Vec Violation) :=
  let rows := xs k.1 k.2
  if rows.val.any failed then .error ()
  else .ok (Vec.from (rows.val.map (render (base k.1 k.2)))
    (by rw [List.length_map]; exact Slice.length_ineq rows))

def body (base : Batch.Base) (xs : Batch.Input) : Body Key (Vec Violation) Unit :=
  fun s k => (resultFor base xs k,s)

/-- No axiom about the visit: the handler runs the extracted solutions loop. -/
noncomputable def handler (base : Batch.Base) (xs : Batch.Input) :
    budget.Session Cache Key (Vec Violation) Unit :=
  { memory errors (body base xs) with
    inner := fun s k => do
      let solution : evaluation.Solution Unit Algebra.Row Violation Unit :=
        ⟨fun r => .ok (failed r),.ok (),fun _ r => .ok (render (base k.1 k.2) r)⟩
      let result ← evaluation.solutions solution () (xs k.1 k.2)
      .ok (result,s) }

private theorem law (base : Batch.Base) (xs : Batch.Input) :
    Session (handler base xs) id errors (body base xs) := by
  have m := session_witness errors (body base xs)
  refine ⟨m.hit,m.push,m.bill,?_,m.pop,m.put,m.fail⟩
  intro s k
  let solution : evaluation.Solution Unit Algebra.Row Violation Unit :=
    ⟨fun r => .ok (failed r),.ok (),fun _ r => .ok (render (base k.1 k.2) r)⟩
  have ok : Constraints.Source.SolutionLaw solution () failed (render (base k.1 k.2)) () :=
    ⟨fun _ => rfl,rfl,fun _ => rfl⟩
  unfold handler
  apply Aeneas.Std.WP.spec_bind (Constraints.Source.solutions_correct ok (xs k.1 k.2))
  intro out eq
  rw [Aeneas.Std.WP.spec_ok]
  unfold Constraints.solutions at eq
  unfold body resultFor
  dsimp only
  split <;> rename_i failedRow <;> cases out <;>
    simp [failedRow,Constraints.Source.reports,observe,Vec.eq_iff,Vec.from_val] at eq ⊢
  assumption

def Accurate (base : Batch.Base) (xs : Batch.Input) (s : Cache) :=
  ∀ k v, s.cache k = some v → resultFor base xs k = .ok v

abbrev memo (base : Batch.Base) (xs : Batch.Input) (depth work : Usize) :=
  stepVisit errors depth work (body base xs)

private theorem one (base : Batch.Base) (xs : Batch.Input) (depth work : Usize)
    (s : Cache) (k : Key) (good : Ready work s) (valid : Accurate base xs s)
    (positive : 0 < depth.val) (space : s.spent < work.val) :
    ∃ t, Ready work t ∧ Accurate base xs t ∧ t.spent ≤ s.spent + 1 ∧
      memo base xs depth work s k.1 k.2 =
        (Batch.raw base xs () k.1 k.2).map (fun p => (p.1,t)) := by
  have unpack : Batch.raw base xs () k.1 k.2 = (resultFor base xs k).map (fun v => (v.val,())) := by
    unfold Batch.raw Constraints.solutions resultFor
    dsimp only
    split <;> simp [Except.map,Vec.from_val]
  rw [unpack]
  unfold memo stepVisit run
  dsimp only
  cases hit : s.cache k with
  | some v =>
    refine ⟨s,good,valid,Nat.le_succ _,?_⟩
    rw [valid k v hit]
    rfl
  | none =>
    have idle := good.2.1 k
    have hd : ¬ s.depth + 1 > depth.val := by have := good.1; omega
    have hw : ¬ s.spent + 1 > work.val := by omega
    have back : leave { enter s k with spent := s.spent + 1 } k =
        {s with spent := s.spent + 1} := by
      exact balanced {s with spent := s.spent + 1} k idle
    simp only [idle, Bool.false_eq_true, hd, hw, ite_false, body]
    cases ans : resultFor base xs k with
    | error e => exact ⟨s,good,valid,Nat.le_succ _,rfl⟩
    | ok v =>
      simp only [finish,back]
      refine ⟨save {s with spent := s.spent + 1} k v,
        ⟨good.1,good.2.1,space⟩,?_,Nat.le_refl _,rfl⟩
      intro i r h
      by_cases same : i = k
      · subst i
        simp [save] at h
        exact h ▸ ans
      · apply valid
        simpa [save,same] using h

/-- The cache is transparent to the entire ordered multiset of emitted
rows, including a late failure after a prefix containing repeated keys. -/
theorem transparent (base : Batch.Base) (xs : Batch.Input) (depth work : Usize)
    (positive : 0 < depth.val) (todo : List Key) (s : Cache)
    (good : Ready work s) (valid : Accurate base xs s)
    (space : s.spent + todo.length ≤ work.val) :
    (evaluate (memo base xs depth work) s todo).map Prod.fst =
      (evaluate (Batch.raw base xs) () todo).map Prod.fst := by
  induction todo generalizing s with
  | nil => rfl
  | cons pair todo ih =>
    obtain ⟨a,b⟩ := pair
    rw [List.length_cons] at space
    obtain ⟨t,next,sound,paid,h⟩ := one base xs depth work s (a,b) good valid positive (by omega)
    dsimp only at h
    rw [evaluate,evaluate,h]
    cases step : Batch.raw base xs () a b with
    | error => rfl
    | ok pair =>
      obtain ⟨rows,⟨⟩⟩ := pair
      have more := ih t next sound (by omega)
      cases u : evaluate (memo base xs depth work) t todo <;>
        cases v : evaluate (Batch.raw base xs) () todo <;>
        simp [u,v,Except.map] at more ⊢; exact more

private def done {C : Type} (_ : C) : Aeneas.Std.Result (core.result.Result Unit Unit) :=
  .ok (.Ok ())

theorem cached_direct_exact {rows : report.Row Violation} {key : Violation → _root_.String}
    {g : Graph} {focus : Option Term} {selected : List Job}
    (base : Batch.Base) (xs : Batch.Input) (vec : Vector rows key)
    (gs : Slice (report.Group Term)) (depth work : Usize) (positive : 0 < depth.val)
    (room : (jobs (gs.val.map group)).length ≤ work.val)
    (cap : Fits (memo base xs depth work) empty [] (jobs (gs.val.map group)))
    (prepared : Prepared g focus (Batch.directVisit base xs) selected (Batch.layout (gs.val.map group))) :
    report.aggregate rows (adapter (handler base xs) id depth work done) gs
      ⟨empty, by simp [Ready,empty]⟩ ⦃ r =>
        Batch.Correct (gs.val.map group) (RDF.Validation.report g selected focus) False (view r) ⦄ := by
  have inner : Framed (body base xs) work.val := fun s _ fits => unchanged s _ fits
  have finishLaw : ∀ c : Cache, done c ⦃ r => status r = (fun _ : Cache => Except.ok ()) (id c) ⦄ :=
    fun _ => by simp [done,status]
  have result := report_exact (law base xs) depth work inner
    (last := done) (check := fun _ => .ok ()) finishLaw vec gs empty rfl
    (Nat.le_trans room (by scalar_tac)) cap
  apply Aeneas.Std.WP.spec_mono result
  intro r actual
  have wanted := Batch.expected_correct key (fun _ => .ok ()) () _
    (Batch.raw_local base xs) prepared
  have same := transparent base xs depth work positive (jobs (gs.val.map group)) empty
    (by simp [Ready,empty]) (by simp [Accurate,empty]) (by simpa [empty] using room)
  have noLate : Batch.Late (Batch.raw base xs) (fun _ => .ok ()) () (jobs (gs.val.map group)) =
      False := by simp [Batch.Late]
  rw [noLate] at wanted
  rw [actual]
  unfold expected
  unfold expected at wanted
  unfold memo at same
  cases a : evaluate (stepVisit errors depth work (body base xs)) empty (jobs (gs.val.map group)) <;>
    cases b : evaluate (Batch.raw base xs) () (jobs (gs.val.map group)) <;>
    simp [a,b,Except.map] at same wanted ⊢
  · exact wanted
  · rwa [same]

end CachedDirect
