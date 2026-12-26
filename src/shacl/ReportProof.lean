import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ShaclRust
import src.shacl.report

open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas

namespace ShaclReport.Source

variable {T R S C E : Type}

def group (g : report.Group T) : Group T := ⟨g.shape, g.nodes.val⟩

def view (x : core.result.Result (report.Report T R) E) : Except E (Summary T R) :=
  match x with
  | .Ok r => .ok ⟨r.coverage.val.map group, r.checked.val, r.targets.val, r.violations.val,
      r.count.val, r.conforms⟩
  | .Err e => .error e

def answer (see : C → S) (p : core.result.Result (alloc.vec.Vec R) E × C) :
    Except E (List R × S) :=
  match p.1 with
  | .Ok v => .ok (v.val, see p.2)
  | .Err e => .error e

def status : core.result.Result Unit E → Except E Unit
  | .Ok _ => .ok ()
  | .Err e => .error e

variable {rows : report.Row R} {ctx : report.Evaluation C T R E}
    {see : C → S} {visit : Visit T S R E} {check : S → Except E Unit}

/-- S3 supplies one fallible visit. Delayed errors are checked separately. -/
structure Visits (ctx : report.Evaluation C T R E) (see : C → S) (visit : Visit T S R E)
    (check : S → Except E Unit) : Prop where
  one : ∀ c t n, ctx.visit c t n ⦃ r => answer see r = visit (see c) t n ⦄
  last : ∀ c, ctx.check c ⦃ r => status r = check (see c) ⦄

variable [BEq R] {key : R → _root_.String}

/-- Standard Vec operations. After stable sorting by canonical JSON, equal
    rows are adjacent. The dedup premise only applies to this sorted input. -/
structure Vector (rows : report.Row R) (key : R → _root_.String) : Prop where
  extend : ∀ (v w : alloc.vec.Vec R), v.val.length + w.val.length ≤ Usize.max →
    rows.extend v w ⦃ r => r.val = v.val ++ w.val ⦄
  sort : ∀ v, rows.sort v ⦃ r =>
    r.val = v.val.mergeSort (fun a b => decide (key a ≤ key b)) ⦄
  dedup : ∀ (v : alloc.vec.Vec R) (xs : List R),
    v.val = xs.mergeSort (fun a b => decide (key a ≤ key b)) →
    rows.dedup v ⦃ r => r.val = v.val.eraseDups ⦄

private def run (f : Visit T S R E) (s : S) (acc : List R) (todo : List (T × T)) :=
  (evaluate f s todo).map fun (more, last) => (acc ++ more, last)

omit [BEq R] in
private theorem run_cons (f : Visit T S R E) (s : S) (acc : List R) (t n : T)
    (todo : List (T × T)) :
    run f s acc ((t,n) :: todo) =
      match f s t n with
      | .error e => .error e
      | .ok (vs,next) => run f next (acc ++ vs) todo := by
  unfold run
  rw [evaluate]
  cases f s t n with
  | error => rfl
  | ok p =>
    rcases p with ⟨xs,next⟩
    dsimp only
    cases evaluate f next todo <;> simp [Except.map]

omit [BEq R] in
private theorem run_append (f : Visit T S R E) (s : S) (acc : List R) (a b : List (T × T)) :
    run f s acc (a ++ b) =
      match run f s acc a with
      | .error e => .error e
      | .ok (vs,next) => run f next vs b := by
  induction a generalizing s acc with
  | nil => simp [run, evaluate, Except.map]
  | cons p a ih =>
    rcases p with ⟨t,n⟩
    rw [List.cons_append, run_cons, run_cons]
    cases f s t n with
    | error => rfl
    | ok p => exact ih _ _

/-- Every successful prefix must fit, even when a later visit fails.
    No assumption about the success or the contents of any visit. -/
def Fits (f : Visit T S R E) (s : S) (acc : List R) (todo : List (T × T)) : Prop :=
  ∀ a b, todo = a ++ b → ∀ vs last, run f s acc a = .ok (vs, last) → vs.length ≤ Usize.max

omit [BEq R] in
private theorem fits_append {s : S} {acc : List R} {a b : List (T × T)}
    (ok : Fits visit s acc (a ++ b)) :
    Fits visit s acc a ∧ ∀ vs last, run visit s acc a = .ok (vs, last) → Fits visit last vs b := by
  constructor
  · intro l r h
    exact ok l (r ++ b) (by rw [h, List.append_assoc])
  · intro vs last h l r eq
    rw [eq] at ok
    exact ok (a ++ l) r (by rw [List.append_assoc]) |> fun part xs final result =>
      part xs final (by rw [run_append, h]; exact result)

def visited (see : C → S) (p : core.result.Result Unit E × C × alloc.vec.Vec R) :
    Except E (List R × S) :=
  match p.1 with
  | .Ok _ => .ok (p.2.2.val, see p.2.1)
  | .Err e => .error e

private theorem group_loop (v : Visits ctx see visit check) (vec : Vector rows key)
    (t : T) (c : C) (out : alloc.vec.Vec R) (nodes : Slice T) (j : Usize)
    (cap : Fits visit (see c) out.val ((nodes.val.drop j.val).map (t, ·))) :
    report.visit_group_loop rows ctx t c out nodes j ⦃ r =>
      visited see r = run visit (see c) out.val ((nodes.val.drop j.val).map (t, ·)) ⦄ := by
  rw [report.visit_group_loop.eq_def]
  dsimp only
  split
  · have fits : j.val < nodes.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits, List.map_cons] at cap ⊢
    rw [run_cons]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec nodes j fits)
    intro node read
    rw [← read] at cap ⊢
    apply Aeneas.Std.WP.spec_bind (v.one c t node)
    rintro ⟨res,next⟩ hit
    rw [← hit]
    cases res with
    | Err => simp [answer, visited]
    | Ok more =>
      have first : run visit (see c) out.val [(t,node)] = .ok (out.val ++ more.val, see next) := by
        rw [run_cons, ← hit]
        simp [answer, run, evaluate, Except.map]
      have bound := cap [(t,node)] ((nodes.val.drop (j.val+1)).map (t, ·)) rfl _ _ first
      rw [List.length_append] at bound
      apply Aeneas.Std.WP.spec_bind (vec.extend out more bound)
      intro longer appended
      step as ⟨k, advanced⟩
      apply Aeneas.Std.WP.spec_mono (group_loop v vec t next longer nodes k (by
        rw [appended, advanced]
        exact (fits_append (a := [(t,node)]) (b := (nodes.val.drop (j.val + 1)).map (t, ·))
          cap).2 _ _ first))
      intro r h
      rw [h, appended, advanced]
      rfl
  · have past : nodes.val.length ≤ j.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp [visited, run, evaluate, Except.map]
termination_by nodes.val.length - j.val
decreasing_by scalar_decr_tac

private def finish (check : S → Except E Unit) (total : Nat) :
    Except E (List R × S) → Except E (Nat × List R)
  | .error e => .error e
  | .ok (vs,last) => (check last).map fun _ => (total, vs)

def collected : core.result.Result (Usize × alloc.vec.Vec R) E → Except E (Nat × List R)
  | .Err e => .error e
  | .Ok (n,vs) => .ok (n.val, vs.val)

private def pending (gs : Slice (report.Group T)) (i : Usize) :=
  jobs ((gs.val.drop i.val).map group)

private theorem collect_loop (v : Visits ctx see visit check) (vec : Vector rows key)
    (gs : Slice (report.Group T)) (c : C) (out : alloc.vec.Vec R) (n i : Usize)
    (room : n.val + (pending gs i).length ≤ Usize.max)
    (cap : Fits visit (see c) out.val (pending gs i)) :
    report.collect_loop rows ctx gs c out n i ⦃ r =>
      collected r = finish check (n.val + (pending gs i).length)
        (run visit (see c) out.val (pending gs i)) ⦄ := by
  rw [report.collect_loop.eq_def]
  dsimp only
  split
  · have fits : i.val < gs.val.length := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec gs i fits)
    intro g read
    have parts : pending gs i = g.nodes.val.map (g.shape, ·) ++
        jobs ((gs.val.drop (i.val + 1)).map group) := by
      unfold pending
      rw [List.drop_eq_getElem_cons fits, ← read]
      rfl
    rw [parts, List.length_append, List.length_map] at room ⊢
    rw [parts] at cap
    obtain ⟨front,back⟩ := fits_append cap
    rw [run_append]
    have single : report.visit_group rows ctx g c out ⦃ r =>
        visited see r = run visit (see c) out.val (g.nodes.val.map (g.shape, ·)) ⦄ := by
      have zero : (0#usize).val = 0 := by decide
      simpa only [report.visit_group, alloc.vec.Vec.deref, Slice.from_val, zero, List.drop_zero]
        using group_loop v vec g.shape c out (alloc.vec.Vec.deref g.nodes) 0#usize (by
          simpa only [alloc.vec.Vec.deref, Slice.from_val, zero, List.drop_zero] using front)
    apply Aeneas.Std.WP.spec_bind single
    rintro ⟨result,next,longer⟩ h
    rw [← h]
    cases result with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        visited, finish, collected]
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      have size : (alloc.vec.Vec.len g.nodes).val = g.nodes.val.length := rfl
      step as ⟨m, counted⟩
      step as ⟨k, advanced⟩
      apply Aeneas.Std.WP.spec_mono (collect_loop v vec gs next longer m k (by
        unfold pending
        rw [advanced, counted, size]; omega) (by
        unfold pending
        rw [advanced]
        exact back longer.val (see next) h.symm))
      intro r eq
      rw [eq]
      unfold pending
      rw [counted, size, advanced, Nat.add_assoc]
      rfl
  · have past : gs.val.length ≤ i.val := by scalar_tac
    have nil : pending gs i = [] := by simp [pending, List.drop_of_length_le past, jobs]
    rw [nil]
    apply Aeneas.Std.WP.spec_bind (v.last c)
    intro result checked
    simp only [run, evaluate, Except.map, List.append_nil, finish, ← checked]
    cases result <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        status, collected]
termination_by gs.val.length - i.val
decreasing_by scalar_decr_tac

private theorem collected_expected (v : Visits ctx see visit check) (vec : Vector rows key)
    (gs : Slice (report.Group T)) (c : C)
    (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : Fits visit (see c) [] (jobs (gs.val.map group))) :
    report.collect rows ctx gs c ⦃ r =>
      (collected r).map (fun p => { summarize key (gs.val.map group) p.2 with targets := p.1 }) =
        expected key visit check (see c) (gs.val.map group) ⦄ := by
  have zero : (0#usize).val = 0 := by decide
  have empty : (alloc.vec.Vec.new R).val = [] := rfl
  have all := collect_loop v vec gs c (alloc.vec.Vec.new R) 0#usize 0#usize (by
    simpa [pending, zero] using room) (by simpa [pending, zero, empty] using cap)
  simp only [pending, zero, empty, List.drop_zero, Nat.zero_add] at all
  unfold report.collect
  apply Aeneas.Std.WP.spec_mono all
  intro result checked
  unfold expected
  unfold run at checked
  cases eval : evaluate visit (see c) (jobs (gs.val.map group)) with
  | error e => simp [eval, Except.map, finish] at checked; rw [checked]; rfl
  | ok p =>
    rcases p with ⟨vs, last⟩
    cases err : check last <;>
      simp [eval, Except.map, finish, err] at checked ⊢ <;> rw [checked]; rfl

private theorem summary_correct (vec : Vector rows key) (gs : Slice (report.Group T))
    (n : Usize) (raw : List R) (sorted : alloc.vec.Vec R)
    (ordered : sorted.val = raw.mergeSort (fun a b => decide (key a ≤ key b))) :
    report.summarize rows gs n sorted ⦃ r =>
      view (E := E) (.Ok r) = .ok { summarize key (gs.val.map group) raw with targets := n.val } ⦄ := by
  unfold report.summarize
  apply Aeneas.Std.WP.spec_bind (vec.dedup sorted raw ordered)
  intro final unique
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.is_empty.spec final)
  intro b test
  simp [view, summarize, alloc.vec.Vec.len, Slice.len, unique, ordered]
  rw [Bool.eq_iff_iff, test]
  simp [alloc.vec.Vec.length, unique, ordered]

/-- Source refinement of the ordered visit list and atomic report. No
    assumption about shape counts, target totals or successful completion. -/
theorem aggregate_correct (v : Visits ctx see visit check) (vec : Vector rows key)
    (gs : Slice (report.Group T)) (c : C)
    (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : Fits visit (see c) [] (jobs (gs.val.map group))) :
    report.aggregate rows ctx gs c ⦃ r =>
      view r = expected key visit check (see c) (gs.val.map group) ⦄ := by
  unfold report.aggregate
  apply Aeneas.Std.WP.spec_bind (collected_expected v vec gs c room cap)
  intro result ready
  rw [← ready]
  cases result with
  | Err => simp [view, collected, Except.map]
  | Ok pair =>
    rcases pair with ⟨n, raw⟩
    apply Aeneas.Std.WP.spec_bind (vec.sort raw)
    intro sorted ordered
    apply Aeneas.Std.WP.spec_bind (summary_correct (E := E) vec gs n raw.val sorted ordered)
    intro result correct
    rw [Aeneas.Std.WP.spec_ok]
    simpa only [collected, Except.map] using correct

def pollResult {P : Type} (r : core.result.Result Unit E × P) : Except E P :=
  (status r.1).map fun _ => r.2

/-- The original visit result is refined by the two phase checkpoints.
    The observations can change between polls. Shared-scope timing and the
    cancellation token are supplied by the concrete Rust adapter. -/
theorem aggregate_checked_correct {P : Type} (gate : report.Checkpoint P E)
    (poll : P → Except E P) (stepPoll : ∀ p, gate.poll p ⦃ r => pollResult r = poll p ⦄)
    (v : Visits ctx see visit check) (vec : Vector rows key)
    (gs : Slice (report.Group T)) (c : C) (p : P)
    (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : Fits visit (see c) [] (jobs (gs.val.map group))) :
    report.aggregate_checked rows ctx gate gs c p ⦃ r =>
      view r = reportCheck poll p (expected key visit check (see c) (gs.val.map group)) ⦄ := by
  unfold report.aggregate_checked
  apply Aeneas.Std.WP.spec_bind (collected_expected v vec gs c room cap)
  intro result ready
  rw [← ready]
  cases result with
  | Err => simp [view, collected, reportCheck, Except.map]
  | Ok pair =>
    rcases pair with ⟨n, raw⟩
    simp only [collected, Except.map, reportCheck]
    apply Aeneas.Std.WP.spec_bind (stepPoll p)
    rintro ⟨first, next⟩ observed
    rw [← observed]
    cases first with
    | Err => simp [pollResult, status, view, Except.map, Except.bind]
    | Ok value =>
      cases value
      simp only [pollResult, status, Except.map, Except.bind]
      apply Aeneas.Std.WP.spec_bind (vec.sort raw)
      intro sorted ordered
      apply Aeneas.Std.WP.spec_bind (stepPoll next)
      rintro ⟨last, final⟩ observed
      rw [← observed]
      cases last with
      | Err => simp [pollResult, status, view, Except.map]
      | Ok value =>
        cases value
        simp only [pollResult, status, Except.map]
        apply Aeneas.Std.WP.spec_bind (summary_correct (E := E) vec gs n raw.val sorted ordered)
        intro result correct
        rw [Aeneas.Std.WP.spec_ok]
        exact correct

open Lean in
run_cmd do
  for n in [``aggregate_correct, ``aggregate_checked_correct, ``membership, ``distinct, ``conforms_iff] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end ShaclReport.Source
