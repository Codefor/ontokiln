import src.shacl.RdfBatch
import src.shacl.ReportProof
import src.shacl.EvaluationProof

/-! S3 → S4. A single visit may emit duplicate rows. Compare typed
violation sets only after all visits. Neither a failing SELECT nor a late
storage error may publish an earlier prefix. The specialized callback
executes the extracted Rust solutions loop on supplied SELECT bindings. -/
open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas
open ShaclReport ShaclReport.Source RDF RDF.Validation

namespace Batch
variable {S C E : Type} {g : Graph} {focus : Option Term} {selected : List Job}
    {visit : Visit Term S Violation E} {check : S → Except E Unit} {inspectNode : Inspect}
    {rows : report.Row Violation} {key : Violation → _root_.String}

def same (a b : List Violation) := ∀ r, r ∈ a ↔ r ∈ b

def layout (groups : List (ShaclReport.Group Term)) : Coverage :=
  groups.map fun item => (item.shape,item.nodes)

private theorem schedule (gs : List (ShaclReport.Group Term)) : work (layout gs) = jobs gs := by
  simp [work,layout,jobs,List.flatMap_map]

def Local (call : Visit Term S Violation E) (spec : Inspect) :=
  ∀ s t n, Option.Rel same (((call s t n).toOption).map Prod.fst) (spec t n)

private theorem trace_exact (law : Local visit inspectNode) (s : S) (todo : List (Term × Term)) :
    Option.Rel same ((evaluate visit s todo).toOption.map Prod.fst) (trace inspectNode todo) := by
  induction todo generalizing s with
  | nil => exact .some (fun _ => Iff.rfl)
  | cons pair todo ih =>
    obtain ⟨t,n⟩ := pair
    have h := law s t n
    rw [evaluate,trace]
    cases x : visit s t n with
    | error e =>
      cases y : inspectNode t n <;> rw [x,y] at h
      · exact .none
      · cases h
    | ok pair =>
      obtain ⟨vs,next⟩ := pair
      cases y : inspectNode t n <;> rw [x,y] at h
      · cases h
      cases h with
      | some first =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        have tail := ih next
        cases z : evaluate visit next todo with
        | error e =>
          cases w : trace inspectNode todo <;> rw [z,w] at tail
          · exact .none
          · cases tail
        | ok p =>
          obtain ⟨us,last⟩ := p
          cases w : trace inspectNode todo <;> rw [z,w] at tail
          · cases tail
          cases tail with
          | some rest =>
            refine .some ?_
            intro r
            dsimp only
            rw [List.mem_append,List.mem_append]
            exact or_congr (first r) (rest r)

/-- Membership and counts are checked against the independent RDF report.
Order within the emitted violations is intentionally not observable. -/
def Correct (groups : List (ShaclReport.Group Term)) (ref : Option Report) (late : Prop) :
    Except E (Summary Term Violation) → Prop
  | .error _ => ref = none ∨ late
  | .ok out => ¬late ∧ ∃ wanted, ref = some wanted ∧ layout out.coverage = wanted.coverage ∧
      out.checked = groups.length ∧ out.targets = (jobs groups).length ∧
      out.violations.Perm wanted.violations ∧ out.count = wanted.violations.length ∧
      (out.conforms = true ↔ wanted.violations = [])

def Late (visit : Visit Term S Violation E) (check : S → Except E Unit)
    (s : S) (todo : List (Term × Term)) :=
  ∃ vs last e, evaluate visit s todo = .ok (vs,last) ∧ check last = .error e

theorem expected_correct (key : Violation → _root_.String) (check : S → Except E Unit)
    (s : S) (groups : List (ShaclReport.Group Term)) (law : Local visit inspectNode)
    (prepared : Prepared g focus inspectNode selected (layout groups)) :
    Correct groups (RDF.Validation.report g selected focus)
      (Late visit check s (jobs groups)) (expected key visit check s groups) := by
  rw [report_trace prepared,schedule,expected]
  have rel := trace_exact law s (jobs groups)
  cases a : evaluate visit s (jobs groups) with
  | error e =>
    cases b : trace inspectNode (jobs groups) <;> rw [a,b] at rel
    · exact Or.inl rfl
    · cases rel
  | ok p =>
    obtain ⟨vs,last⟩ := p
    dsimp only
    cases d : check last with
    | error e => exact Or.inr ⟨vs,last,e,a,d⟩
    | ok u =>
      cases b : trace inspectNode (jobs groups) <;> rw [a,b] at rel
      · cases rel
      case some wanted =>
        cases rel with
        | some equal =>
          have perm : (summarize key groups vs).violations.Perm (RDF.distinct wanted) := by
            apply (List.perm_ext_iff_of_nodup (ShaclReport.distinct _ _ _) (distinct_nodup _)).mpr
            intro v
            rw [membership,mem_distinct]
            exact equal v
          refine ⟨by simp [Late,a,d],_,rfl,rfl,rfl,rfl,perm,perm.length_eq,?_⟩
          change (summarize key groups vs).violations.isEmpty = true ↔ RDF.distinct wanted = []
          rw [List.isEmpty_iff,← List.length_eq_zero_iff,← List.length_eq_zero_iff,perm.length_eq]

theorem aggregate_exact {ctx : report.Evaluation C Term Violation E} {see : C → S}
    (visits : Visits ctx see visit check) (vec : Vector rows key)
    (gs : Slice (report.Group Term)) (c : C)
    (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : Fits visit (see c) [] (jobs (gs.val.map group)))
    (law : Local visit inspectNode)
    (prepared : Prepared g focus inspectNode selected (layout (gs.val.map group))) :
    report.aggregate rows ctx gs c ⦃ r =>
      Correct (gs.val.map group) (RDF.Validation.report g selected focus)
        (Late visit check (see c) (jobs (gs.val.map group))) (view r) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (aggregate_correct visits vec gs c room cap)
  intro r answer
  rw [answer]
  exact expected_correct key check (see c) _ law prepared

/-- Parsed rows for one direct SPARQL constraint per visit. The concrete
binding source and JSON codec are deliberately outside this callback. -/
abbrev Input := Term → Term → Slice Algebra.Row
abbrev Base := Term → Term → Violation

def raw (base : Base) (xs : Input) : Visit Term Unit Violation Unit := fun _ t n =>
  (Constraints.solutions failed (render (base t n)) () (xs t n).val).map (·,())

def directVisit (base : Base) (xs : Input) : Inspect := fun t n => direct (base t n) (xs t n).val

noncomputable def driver (base : Base) (xs : Input) :
    report.Evaluation Unit Term Violation Unit where
  visit := fun _ t n => do
    let adapter : evaluation.Solution Unit Algebra.Row Violation Unit :=
      ⟨fun r => .ok (failed r),.ok (),fun _ r => .ok (render (base t n) r)⟩
    let reports ← evaluation.solutions adapter () (xs t n)
    .ok (reports,())
  check := fun _ => .ok (.Ok ())

private theorem calls (base : Base) (xs : Input) :
    Visits (driver base xs) id (raw base xs) (fun _ => .ok ()) := by
  constructor
  · intro c t n
    let adapter : evaluation.Solution Unit Algebra.Row Violation Unit :=
      ⟨fun r => .ok (failed r),.ok (),fun _ r => .ok (render (base t n) r)⟩
    have ok : Constraints.Source.SolutionLaw adapter () failed (render (base t n)) () :=
      ⟨fun _ => rfl,rfl,fun _ => rfl⟩
    unfold driver
    apply Aeneas.Std.WP.spec_bind (Constraints.Source.solutions_correct ok (xs t n))
    intro out eq
    rw [Aeneas.Std.WP.spec_ok]
    unfold raw
    rw [← eq]
    cases out <;> rfl
  · intro c
    simp [driver,status]

theorem raw_local (base : Base) (xs : Input) : Local (raw base xs) (directVisit base xs) := by
  intro s t n
  unfold raw directVisit direct Constraints.solutions
  split
  · exact .none
  · exact .some (fun v => (mem_distinct v _).symm)

theorem direct_exact (base : Base) (xs : Input) (vec : Vector rows key)
    (gs : Slice (report.Group Term))
    (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : Fits (raw base xs) () [] (jobs (gs.val.map group)))
    (prepared : Prepared g focus (directVisit base xs) selected (layout (gs.val.map group))) :
    report.aggregate rows (driver base xs) gs () ⦃ r =>
      Correct (gs.val.map group) (RDF.Validation.report g selected focus) False (view r) ⦄ := by
  have result := aggregate_exact (calls base xs) vec gs () room cap (raw_local base xs) prepared
  simpa only [show Late (raw base xs) (fun _ => .ok ()) (id ()) (jobs (gs.val.map group)) = False
    from by simp [Late]] using result

end Batch
