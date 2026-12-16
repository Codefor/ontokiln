import src.shacl.VisitProof
import src.shacl.ReportProof

/-! The extracted report loop threads the cache and visit count across
all groups. Ghost evidence that each top-level visit has unwound is
discarded on the way into the extracted evaluator and reconstructed on
the way back. A failed visit is returned to the report loop as an error. -/
open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas
open ShaclReport ShaclReport.Source

namespace ShaclBudget.Memo
variable {C T R E : Type} [DecidableEq T]

abbrev Store (T R : Type) := State (T × T) (alloc.vec.Vec R)

def Ready (work : Usize) (s : Store T R) :=
  s.depth = 0 ∧ (∀ k, s.active k = false) ∧ s.spent ≤ work.val

abbrev Root (see : C → Store T R) (work : Usize) := { c : C // Ready work (see c) }

def stepVisit (errors : Errors E) (depth work : Usize)
    (body : Body (T × T) (alloc.vec.Vec R) E) : Visit T (Store T R) R E :=
  fun s t n =>
    match run errors depth.val work.val body s (t,n) with
    | (.error e,_) => .error e
    | (.ok v,last) => .ok (v.val,last)

private def counter (s : Store T R) (work : Usize) (good : Ready work s) :=
  Usize.ofNatCore s.spent (by
    have lim := UScalar.hBounds work
    have le := good.2.2
    omega)

open scoped Classical in
noncomputable def adapter (api : budget.Session C (T × T) (alloc.vec.Vec R) E)
    (see : C → Store T R) (depth work : Usize)
    (last : C → Aeneas.Std.Result (core.result.Result Unit E)) :
    report.Evaluation (Root see work) T R E where
  visit := fun c t n => do
    let (out,next) ← budget.evaluate api c.val (t,n) depth (counter _ work c.property) work
    if h : Ready work (see next) then .ok (out,⟨next,h⟩) else .fail .panic
  check := fun c => last c.val

variable {api : budget.Session C (T × T) (alloc.vec.Vec R) E} {see : C → Store T R}
    {errors : Errors E} {body : Body (T × T) (alloc.vec.Vec R) E}
    {last : C → Aeneas.Std.Result (core.result.Result Unit E)}
    {check : Store T R → Except E Unit}

private theorem link (law : Session api see errors body) (depth work : Usize)
    (inner : Framed body work.val) (finishLaw : ∀ c, last c ⦃ r => status r = check (see c) ⦄) :
    Visits (adapter api see depth work last) (fun c => see c.val)
      (stepVisit errors depth work body) check := by
  constructor
  · intro c t n
    obtain ⟨zero,idle,fits⟩ := c.property
    have room : (see c.val).depth + 1 ≤ Usize.max := by rw [zero]; scalar_tac
    have current : (counter _ work c.property).val = (see c.val).spent :=
      Usize.ofNatCore_val_eq _
    unfold adapter
    apply Aeneas.Std.WP.spec_bind (evaluate_exact law c.val (t,n) depth _ work room current)
    rintro ⟨out,next⟩ answerEq
    have h := run_framed errors depth.val work.val inner (see c.val) (t,n) fits
    rw [← answerEq] at h
    change Restored (see c.val) (see next) work.val at h
    have ok : Ready work (see next) :=
      ⟨h.level.trans zero,fun k => by rw [h.stack]; exact idle k,h.limit⟩
    unfold stepVisit
    rw [← answerEq]
    cases out <;> simp [ok,answer,observe]
  · intro c
    exact finishLaw c.val

/-- An empty request starts with no stack and zero cost. No assumption
about successful evaluation, distinct visits or final data checks. -/
theorem report_exact [BEq R] (law : Session api see errors body) (depth work : Usize)
    (inner : Framed body work.val) (finishLaw : ∀ c, last c ⦃ r => status r = check (see c) ⦄)
    {rows : report.Row R} {key : R → _root_.String} (vec : Vector rows key)
    (gs : Slice (report.Group T)) (c : C) (init : see c = empty)
    (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : Fits (stepVisit errors depth work body) empty [] (jobs (gs.val.map group))) :
    report.aggregate rows (adapter api see depth work last) gs
      ⟨c,by simp [init, Ready, empty]⟩ ⦃ r =>
        view r = expected key (stepVisit errors depth work body) check empty
          (gs.val.map group) ⦄ := by
  have start : Ready work (see c) := by simp [init,Ready,empty]
  have v := link law depth work inner finishLaw
  simpa only [init] using aggregate_correct v vec gs ⟨c,start⟩ room (by simpa only [init] using cap)

end ShaclBudget.Memo
