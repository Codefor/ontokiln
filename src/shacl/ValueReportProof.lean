import src.shacl.NestedProof
import src.shacl.ReportProof
import src.shacl.RdfBatch

/-! S3 → S4. One delegated value constraint per scheduled shape. Inputs
are already resolved path values and report metadata. Run the extracted
child visits, logical scans and final aggregation. The intervening loop
is a typed adapter, checked separately against the Rust call sites. -/
open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas
open RDF RDF.Validation RDF.Validation.Nested ShaclBudget.Memo
open ShaclReport ShaclReport.Source
open NestedSource

namespace ValueReport

inductive Rule where
  | node (child : Term)
  | negated (child : Term)
  | group (op : Op) (children : Slice Term)

structure Plan where
  rule : Term → Rule
  base : Term → Violation
  values : Term → Term → Slice Term

abbrev Step := Request → Term → Except Issue Bool × Request

def check (depth work : Usize) (body : Eval) (rule : Rule) : Step := fun s v =>
  let child := fun t n => invoke depth.val work.val body t (n,v)
  match rule with
  | .node n => child s n
  | .negated n => ((child s n).1.map Bool.not,(child s n).2)
  | .group op ns => combine op child s ns.val

noncomputable def decideAt (api : Machine) (depth work : Usize) (rule : Rule)
    (s : Request) (v : Term) : Aeneas.Std.Result (Except Issue Bool × Request) := do
  let child := childCheck api depth work v
  let (out,next) ← match rule with
    | .node n => child.test s n
    | .negated n => child.test s n
    | .group op ns => constraints.combine child (LogicalList.kind op) ns s
  let result := Constraints.Source.answer out
  .ok (match rule with | .negated _ => result.map Bool.not | _ => result,next)

variable {api : Machine} {body : Eval} {depth work : Usize}

private theorem decide_exact (law : Session api id errors body) (space : depth.val < Usize.max)
    (rule : Rule) (s : Request) (v : Term) :
    decideAt api depth work rule s v ⦃ p => p = check depth work body rule s v ⦄ := by
  cases rule with
  | node n =>
    unfold decideAt
    apply Aeneas.Std.WP.spec_bind (call_exact law depth work space v s n)
    rintro ⟨out,next⟩ eq
    simp; exact eq
  | negated n =>
    unfold decideAt
    apply Aeneas.Std.WP.spec_bind (call_exact law depth work space v s n)
    rintro ⟨out,next⟩ eq
    simp
    simp only [check,← eq,id]
  | group op ns =>
    unfold decideAt
    apply Aeneas.Std.WP.spec_bind (LogicalList.combine_exact
      (state := id) (call := fun t n => invoke depth.val work.val body t (n,v))
      (call_exact law depth work space v) op ns s)
    rintro ⟨out,next⟩ eq
    simp; exact eq

/-- Produce rows as each value is checked. The reference instead collects
all answers first, then pairs them with the original terms. -/
noncomputable def emit (api : Machine) (depth work : Usize) (rule : Rule)
    (base : Violation) (focus : Term) (s : Request) :
    List Term → Aeneas.Std.Result (Except Issue (List Violation) × Request)
  | [] => .ok (.ok [],s)
  | v :: vs => do
    let (out,next) ← decideAt api depth work rule s v
    match out with
    | .error e => .ok (.error e,next)
    | .ok pass =>
      let (more,last) ← emit api depth work rule base focus next vs
      let row := atNode base focus v
      .ok (if pass then more else more.map (row :: ·),last)

theorem emit_exact (law : Session api id errors body) (space : depth.val < Usize.max)
    (rule : Rule) (base : Violation) (focus : Term) (s : Request) (vs : List Term) :
    emit api depth work rule base focus s vs ⦃ p =>
      p = valueRows base focus (check depth work body rule) s vs ⦄ := by
  induction vs generalizing s with
  | nil => simp [emit,valueRows,collect,Except.map]
  | cons v vs ih =>
    rw [emit]
    apply Aeneas.Std.WP.spec_bind (decide_exact law space rule s v)
    rintro ⟨out,next⟩ eq
    unfold valueRows
    rw [collect,← eq]
    cases out with
    | error => simp [Except.map]
    | ok pass =>
      apply Aeneas.Std.WP.spec_bind (ih next)
      intro pair same
      rw [same]
      cases pass <;> cases h : (collect (check depth work body rule) next vs).1 <;>
        simp [valueRows,h,Except.map,atNode]

def spec (depth work : Usize) (body : Eval) (plan : Plan) :
    Visit Term Request Violation Issue := fun s t n =>
  let p := valueRows (plan.base t) n (check depth work body (plan.rule t)) s (plan.values t n).val
  p.1.map (·,p.2)

noncomputable def driver (api : Machine) (depth work : Usize) (plan : Plan)
    (last : Request → Except Issue Unit) : report.Evaluation Request Term Violation Issue where
  visit := fun s t n => do
    let (out,next) ← emit api depth work (plan.rule t) (plan.base t) n s (plan.values t n).val
    match out with
    | .error e => .ok (.Err e,next)
    | .ok rows =>
      if h : rows.length ≤ Usize.max then .ok (.Ok (alloc.vec.Vec.from rows h),next)
      else .fail .panic
  check := fun s => match last s with
    | .ok _ => .ok (.Ok ())
    | .error e => .ok (.Err e)

private theorem visits (law : Session api id errors body) (space : depth.val < Usize.max)
    (plan : Plan) (last : Request → Except Issue Unit) :
    Visits (driver api depth work plan last) id (spec depth work body plan) last := by
  constructor
  · intro s t n
    unfold driver
    apply Aeneas.Std.WP.spec_bind (emit_exact law space (plan.rule t) (plan.base t) n s
      (plan.values t n).val)
    rintro ⟨out,next⟩ eq
    unfold spec
    dsimp only [id]
    rw [← eq]
    cases out with
    | error => simp [Except.map,answer]
    | ok rows =>
      have bound := valueRows_bound (plan.base t) n (check depth work body (plan.rule t))
        s (plan.values t n).val rows (congrArg Prod.fst eq.symm)
      have h := Nat.le_trans bound (Slice.length_ineq (plan.values t n))
      simp [h,answer,alloc.vec.Vec.from_val,Except.map]
  · intro s
    cases h : last s <;> simp [driver,h,status]

/-- A model of the vector operations for any sorting key. The key need
not distinguish RDF terms. Equality of rows determines deduplication. -/
theorem vector_witness (key : Violation → _root_.String) :
    ∃ rows : report.Row Violation, Vector rows key := by
  have shrink (xs : List Violation) : xs.eraseDups.length ≤ xs.length := by
    have loop (ys acc : List Violation) :
        (List.eraseDupsBy.loop (· == ·) ys acc).length ≤ ys.length + acc.length := by
      induction ys generalizing acc with
      | nil => simp [List.eraseDupsBy.loop]
      | cons y ys ih =>
        rw [List.eraseDupsBy.loop,List.length_cons]
        split
        · have := ih acc; omega
        · have := ih (y :: acc); rw [List.length_cons] at this; omega
    exact loop xs []
  let pack := fun xs : List Violation =>
    if h : xs.length ≤ Usize.max then Aeneas.Std.Result.ok (alloc.vec.Vec.from xs h)
    else .fail .panic
  refine ⟨⟨fun a b => pack (a.val ++ b.val),
    fun a => pack (a.val.mergeSort (fun x y => decide (key x ≤ key y))),
    fun a => pack a.val.eraseDups⟩,?_,?_,?_⟩
  · intro a b fit
    simp [pack,fit]
  · intro a
    simp [pack]
  · intro a _ _
    have fit := Nat.le_trans (shrink a.val) a.property
    simp [pack,fit]

def candidates (plan : Plan) (todo : List (Term × Term)) :=
  todo.flatMap fun (t,n) => (plan.values t n).val

/-- A bound on input values suffices, even if a later call fails. -/
theorem prefix_capacity (depth work : Usize) (body : Eval) (plan : Plan) (s : Request)
    (todo : List (Term × Term)) (room : (candidates plan todo).length ≤ Usize.max) :
    ShaclReport.Source.Fits (spec depth work body plan) s [] todo := by
  have bound (xs : List (Term × Term)) (start : Request) (vs : List Violation) (last : Request)
      (ok : evaluate (spec depth work body plan) start xs = .ok (vs,last)) :
      vs.length ≤ (candidates plan xs).length := by
    induction xs generalizing start vs with
    | nil => simp [evaluate] at ok; obtain ⟨rfl,_⟩ := ok; simp
    | cons x xs ih =>
      obtain ⟨t,n⟩ := x
      rw [evaluate] at ok
      cases h : spec depth work body plan start t n with
      | error => simp [h] at ok
      | ok p =>
        obtain ⟨rows,next⟩ := p
        have one : rows.length ≤ (plan.values t n).val.length := by
          apply valueRows_bound (plan.base t) n (check depth work body (plan.rule t)) start
          unfold spec at h
          cases e : (valueRows (plan.base t) n (check depth work body (plan.rule t))
            start (plan.values t n).val).1 <;> simp [e,Except.map] at h
          rw [h.1]
        rw [h] at ok
        cases e : evaluate (spec depth work body plan) next xs with
        | error => simp [e,Except.map] at ok
        | ok p =>
          obtain ⟨more,final⟩ := p
          simp [e,Except.map] at ok
          obtain ⟨rfl,rfl⟩ := ok
          simpa only [candidates,List.flatMap_cons,List.length_append] using
            Nat.add_le_add one (ih _ _ e)
  intro a b eq vs last ok
  change (evaluate (spec depth work body plan) s a).map
    (fun p => ([] ++ p.1,p.2)) = .ok (vs,last) at ok
  have le := bound a s vs last (by
    cases h : evaluate (spec depth work body plan) s a <;> simp [h,Except.map] at ok
    exact congrArg Except.ok ok)
  rw [eq] at room
  simp only [candidates,List.flatMap_append,List.length_append] at room
  exact Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ _) room)

/-- Depth and work are the child evaluator's limits. The surrounding
parent's own admission, path resolution and JSON encoding are external.
The cache is shared across the whole batch. No successful visit is assumed. -/
theorem aggregate_values_exact (g : Graph) (lookup : Term → Clause) (fits : NestedSource.Fits lookup)
    (depth work : Usize) (space : depth.val < Usize.max) (plan : Plan)
    (last : Request → Except Issue Unit) {rows : report.Row Violation}
    {key : Violation → _root_.String} (vec : Vector rows key) (gs : Slice (report.Group Term))
    (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : (candidates plan (jobs (gs.val.map group))).length ≤ Usize.max) :
    report.aggregate rows (driver (handler g lookup depth work depth.val) depth work plan last)
      gs empty ⦃ r => view r = expected key
        (spec depth work (layer g lookup depth.val work.val depth.val) plan)
        last empty (gs.val.map group) ⦄ := by
  exact aggregate_correct
    (visits (handler_correct g lookup fits depth work space depth.val) space plan last)
    vec gs empty room (prefix_capacity depth work _ plan empty _ cap)

end ValueReport
