import src.shacl.RdfComposed
import src.shacl.VisitReportProof
import src.shacl.LogicalProof
import src.shacl.RdfBatch

/-! A single cache of vectors for every level, including scheduled roots.
The typed driver receives resolved values and the ordered action stream.
Rust controls entry, accounting, list decisions and batch publication. -/
open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas
open RDF RDF.Validation RDF.Validation.Nested RDF.Validation.Composed
open ShaclBudget.Memo ShaclReport ShaclReport.Source

namespace ComposedSource

abbrev Payload := alloc.vec.Vec Violation
abbrev Cache := Composed.Store Payload
abbrev Machine := budget.Session Cache Key Payload Issue
abbrev Rust (A : Type) := Aeneas.Std.Result A

def codec (w : Usize) : Codec Payload w.val where
  encode xs h := alloc.vec.Vec.from xs (by scalar_tac)
  read v := v.val
  roundtrip _ _ := alloc.vec.Vec.from_val _ _

def small : Action → Prop
  | .group _ names _ _ => names.length ≤ Usize.max
  | _ => True

def Fits (p : Program) : Prop :=
  ∀ k initial xs, p k = some (initial,xs) → ∀ a ∈ xs, small a

noncomputable def visit (api : Machine) (d w : Usize) (s : Cache) (k : Key) :
    Rust (Outcome Payload Payload) := do
  if h : s.depth ≤ d.val ∧ s.spent ≤ w.val then
    let count := Usize.ofNatCore s.spent (by have := UScalar.hBounds w; omega)
    let p ← budget.evaluate api s k d count w
    .ok (observe id p)
  else .ok (.error .invalidState,s)

variable {api : Machine} {body : BodyFn Payload} {d w : Usize}

private theorem visit_exact (law : Session api id errors body) (space : d.val < Usize.max)
    (s : Cache) (k : Key) :
    visit api d w s k ⦃ p => p = call d.val w.val body s k ⦄ := by
  unfold visit call
  split
  next h =>
    have room : (id s).depth + 1 ≤ Usize.max := by simp only [id]; omega
    apply Aeneas.Std.WP.spec_bind (evaluate_exact law s k d _ w room (Usize.ofNatCore_val_eq _))
    intro p same
    simp
    exact same
  · simp

noncomputable def test (api : Machine) (d w : Usize) (v : Term) :
    constraints.Check Cache Term Issue where
  test := fun s n => do
    let (result,t) ← visit api d w s (n,v)
    match result with
    | .error e => .ok (.Err e,t)
    | .ok rows => .ok (.Ok rows.val.isEmpty,t)

private theorem test_exact (law : Session api id errors body) (space : d.val < Usize.max)
    (v : Term) (s : Cache) (n : Term) :
    (test api d w v).test s n ⦃ p =>
      (Constraints.Source.answer p.1,id p.2) =
        conformsAt (codec w).read (call d.val w.val body) v s n ⦄ := by
  unfold test conformsAt
  apply Aeneas.Std.WP.spec_bind (visit_exact law space s (n,v))
  rintro ⟨result,t⟩ eq
  rw [← eq]
  cases result <;> simp [Constraints.Source.answer,Except.map,codec]

private def reportIf (base : Violation) (focus v : Term) (neg : Bool)
    (out : core.result.Result Bool Issue) (t : Cache) : Outcome Payload Rows :=
  match out with
  | .Err e => (.error e,t)
  | .Ok b => (.ok (if b == neg then [atNode base focus v] else []),t)

private theorem reports (base : Violation) (focus v : Term) (neg : Bool)
    (out : core.result.Result Bool Issue) (t : Cache) :
    reportIf base focus v neg out t =
      Composed.bind (Constraints.Source.answer out,id t)
        (fun b u => (.ok (row base focus v (b != neg)),u)) := by
  cases out with
  | Err => rfl
  | Ok b => cases b <;> cases neg <;> rfl

noncomputable def action (api : Machine) (d w : Usize) (focus : Term) (s : Cache) :
    Action → Rust (Outcome Payload Rows)
  | .property n v => do
    let (out,t) ← visit api d w s (n,v)
    .ok (out.map (·.val),t)
  | .node neg n v base => do
    let (out,t) ← (test api d w v).test s n
    .ok (reportIf base focus v neg out t)
  | .group op names v base => do
    if h : names.length ≤ Usize.max then
      let (out,t) ← constraints.combine (test api d w v) (LogicalList.kind op) (Slice.from names h) s
      .ok (reportIf base focus v false out t)
    else .fail .panic

theorem action_exact (law : Session api id errors body) (space : d.val < Usize.max)
    (focus : Term) (s : Cache) (a : Action) (fits : small a) :
    action api d w focus s a ⦃ p =>
      p = one (codec w).read (call d.val w.val body) focus s a ⦄ := by
  cases a with
  | property n v =>
    rw [action,one]
    apply Aeneas.Std.WP.spec_bind (visit_exact law space s (n,v))
    rintro ⟨out,t⟩ eq
    rw [← eq]
    cases out <;> simp [Except.map,Composed.bind,codec]
  | node neg n v base =>
    rw [action,one]
    apply Aeneas.Std.WP.spec_bind (test_exact law space v s n)
    rintro ⟨out,t⟩ eq
    rw [← eq]
    simp [reports]
  | group op names v base =>
    change names.length ≤ Usize.max at fits
    rw [action,one,dite_eq_left fits]
    apply Aeneas.Std.WP.spec_bind (LogicalList.combine_exact
      (state := id) (call := conformsAt (codec w).read (call d.val w.val body) v)
      (test_exact law space v) op (Slice.from names fits) s)
    rintro ⟨out,t⟩ eq
    rw [Slice.from_val] at eq
    simp only [id] at eq
    rw [← eq]
    simp [reports]

/-- Accumulate a prefix as the Rust call sites do. An error discards
the prefix but returns the latest state, including completed children. -/
noncomputable def loop (api : Machine) (d w : Usize) (focus : Term) (s : Cache)
    (acc : Rows) : List Action → Rust (Outcome Payload Rows)
  | [] => .ok (.ok acc,s)
  | a :: xs => do
    let (result,t) ← action api d w focus s a
    match result with
    | .error e => .ok (.error e,t)
    | .ok more => loop api d w focus t (acc ++ more) xs

private def prepend (acc : Rows) (p : Outcome Payload Rows) : Outcome Payload Rows :=
  (p.1.map (acc ++ ·),p.2)

theorem loop_exact (law : Session api id errors body) (space : d.val < Usize.max)
    (focus : Term) (s : Cache) (acc : Rows) (xs : List Action) (fits : ∀ a ∈ xs, small a) :
    loop api d w focus s acc xs ⦃ p =>
      p = prepend acc (sequenceRows (codec w).read (call d.val w.val body) focus s xs) ⦄ := by
  induction xs generalizing acc s with
  | nil => simp [loop,prepend,sequenceRows,Except.map]
  | cons a xs ih =>
    rw [loop,sequenceRows]
    apply Aeneas.Std.WP.spec_bind (action_exact law space focus s a (fits a List.mem_cons_self))
    rintro ⟨out,t⟩ eq
    rw [← eq]
    cases out with
    | error => simp [Composed.bind,prepend,Except.map]
    | ok more =>
      apply Aeneas.Std.WP.spec_mono (ih t (acc ++ more) (fun b h => fits b (by simp [h])))
      intro result same
      rw [same]
      dsimp only [Composed.bind]
      generalize sequenceRows (codec w).read (call d.val w.val body) focus t xs = q
      obtain ⟨r,u⟩ := q
      cases r <;> simp [prepend,Except.map]

noncomputable def handler (prog : Program) (d w : Usize) : Nat → Machine
  | 0 => memory errors (Composed.layer (codec w) prog d.val 0)
  | n+1 =>
    { memory errors (Composed.layer (codec w) prog d.val (n+1)) with
      inner := fun s k => do
        match prog k with
        | none => .ok (.Err .failed,s)
        | some (initial,xs) =>
          let (result,t) ← loop (handler prog d w n) d w k.2 s initial xs
          match result with
          | .error e => .ok (.Err e,t)
          | .ok rows =>
            if h : rows.length ≤ w.val then .ok (.Ok (alloc.vec.Vec.from rows (by scalar_tac)),t)
            else .ok (.Err .work,t) }

theorem handler_exact (prog : Program) (fits : Fits prog) (d w : Usize)
    (space : d.val < Usize.max) (n : Nat) :
    Session (handler prog d w n) id errors (Composed.layer (codec w) prog d.val n) := by
  induction n with
  | zero => rw [handler]; exact session_witness _ _
  | succ n ih =>
    have m := session_witness errors (Composed.layer (codec w) prog d.val (n+1))
    rw [handler]
    refine ⟨m.hit,m.push,m.bill,?_,m.pop,m.put,m.fail⟩
    intro s k
    dsimp only [id]
    rw [Composed.layer]
    dsimp only
    cases eq : prog k with
    | none => simp [observe]
    | some pair =>
      obtain ⟨initial,xs⟩ := pair
      apply Aeneas.Std.WP.spec_bind (loop_exact ih space k.2 s initial xs (fits k _ _ eq))
      intro p same
      rw [same]
      dsimp only [Composed.bind]
      generalize sequenceRows (codec w).read
        (call d.val w.val (Composed.layer (codec w) prog d.val n)) k.2 s xs = q
      obtain ⟨out,t⟩ := q
      cases out with
      | error => simp [prepend,Except.map,observe]
      | ok more =>
        by_cases h : (initial ++ more).length ≤ w.val <;>
          simp only [prepend,Except.map,limit,h,↓reduceDIte] <;>
          simp only [List.length_append] at h <;> simp [observe,codec,h]

theorem root_exact (prog : Program) (fits : Fits prog) (d w : Usize)
    (space : d.val < Usize.max) (k : Key) :
    budget.evaluate (handler prog d w d.val) empty k d 0#usize w ⦃ p =>
      observe id p = run errors d.val w.val (Composed.layer (codec w) prog d.val d.val) empty k ∧
      Valid (observe id p).1 ∧ Restored empty p.2 w.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono
    (evaluate_exact (handler_exact prog fits d w space d.val) empty k d 0#usize w
      (by simp [empty]; scalar_tac) (by simp [empty]))
  intro p same
  have good := safe (codec w) prog d.val empty k (by simp [empty]) (by simp [empty])
  simp only [id] at same
  rw [← same] at good
  exact ⟨same,good⟩

def late (check : Cache → Except Issue Unit) (s : Cache) :
    Rust (core.result.Result Unit Issue) :=
  match check s with
  | .ok _ => .ok (.Ok ())
  | .error e => .ok (.Err e)

/-- Every target pays for its own visit before entering any child, unless
the full report for that key has already been cached within the request. -/
theorem batch_exact (prog : Program) (fits : Fits prog) (d w : Usize)
    (space : d.val < Usize.max) (check : Cache → Except Issue Unit)
    {rows : report.Row Violation} {key : Violation → _root_.String} (vec : Vector rows key)
    (gs : Slice (report.Group Term)) (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : ShaclReport.Source.Fits (stepVisit errors d w (Composed.layer (codec w) prog d.val d.val))
      empty [] (jobs (gs.val.map group))) :
    report.aggregate rows (adapter (handler prog d w d.val) id d w (late check)) gs
      ⟨empty,by simp [Ready,empty]⟩ ⦃ r =>
        view r = expected key (stepVisit errors d w (Composed.layer (codec w) prog d.val d.val))
          check empty (gs.val.map group) ⦄ := by
  exact report_exact (handler_exact prog fits d w space d.val) d w
    (framed _ _ _ _) (fun s => by cases h : check s <;> simp [late,h,status])
    vec gs empty rfl room cap

/-- Observe the child and its siblings at one value. The second WP on
the sibling input observes the state of the scan inside qualifies. The
by-value Rust wrapper exposes only the decision, so the projections both
start from t. Neither threaded state nor any charge is applied twice. -/
def qualifiedStep (api : Machine) (d w : Usize) (child : Term) (xs : Slice Term)
    (v : Term) (s : Cache) (post : Outcome Payload Bool → Prop) : Prop :=
  let check := test api d w v
  check.test s child ⦃ r =>
    match r.1 with
    | .Err e => post (.error e,r.2)
    | .Ok b => let t := r.2
      constraints.qualifies check b xs t ⦃ out =>
        constraints.scan check xs false t ⦃ last =>
          post (Constraints.Source.answer out,last.2) ⦄ ⦄ ⦄

theorem qualified_step_exact (law : Session api id errors body) (space : d.val < Usize.max)
    (child : Term) (xs : Slice Term) (v : Term) (s : Cache)
    (post : Outcome Payload Bool → Prop)
    (accept : post (qualifiedValue (conformsAt (codec w).read (call d.val w.val body) v)
      child xs.val s)) :
    qualifiedStep api d w child xs v s post := by
  unfold qualifiedStep
  apply Aeneas.Std.WP.spec_mono (test_exact law space v s child)
  rintro ⟨out,t⟩ same
  rw [qualifiedValue,← same] at accept
  cases out with
  | Err e => exact accept
  | Ok b =>
    apply Aeneas.Std.WP.spec_mono (LogicalList.qualifies_state
      (state := id) (call := conformsAt (codec w).read (call d.val w.val body) v)
      (test_exact law space v) b xs t)
    intro a reached
    apply Aeneas.Std.WP.spec_mono reached
    intro p eq
    simp only [id] at eq
    rw [eq]
    exact accept

/-- Continuation model of the outer value loop, with mathematical
counts. The Rust value enumeration and u64 increment are not extracted. -/
def countVisits (api : Machine) (d w : Usize) (child : Term) (xs : Slice Term)
    (post : Outcome Payload Nat → Prop) : List Term → Cache → Nat → Prop
  | [], s, n => post (.ok n,s)
  | v :: vs, s, n => qualifiedStep api d w child xs v s fun p =>
    match p with
    | (.error e,t) => post (.error e,t)
    | (.ok b,t) => countVisits api d w child xs post vs t (if b then n+1 else n)

private theorem count_loop (law : Session api id errors body) (space : d.val < Usize.max)
    (child : Term) (xs : Slice Term) (post : Outcome Payload Nat → Prop)
    (vs : List Term) (s : Cache) (n : Nat)
    (accept : let result := qualifiedCount (conformsAt (codec w).read (call d.val w.val body)) child xs.val s vs
      post (result.1.map (n + ·),result.2)) :
    countVisits api d w child xs post vs s n := by
  induction vs generalizing s n with
  | nil => simpa [countVisits,qualifiedCount,collect,Except.map] using accept
  | cons v vs ih =>
    rw [countVisits]
    apply qualified_step_exact law space
    simp only [qualifiedCount,collect] at accept
    cases r : qualifiedValue (conformsAt (codec w).read (call d.val w.val body) v)
        child xs.val s with
    | mk q t =>
      rw [r] at accept
      cases q with
      | error => exact accept
      | ok b =>
        apply ih
        unfold qualifiedCount
        dsimp only at accept ⊢
        generalize collect (fun st v => qualifiedValue (conformsAt (codec w).read
          (call d.val w.val body) v) child xs.val st) t vs = rest at accept ⊢
        obtain ⟨ans,u⟩ := rest
        cases ans <;> cases b <;>
          simpa [Except.map,List.count_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using accept

/-- Instantiate the callbacks with the recursive cache of complete reports.
A later failure discards the accumulated count, not the state of the visit. -/
theorem qualified_count_exact (prog : Program) (fits : Fits prog) (d w : Usize)
    (space : d.val < Usize.max) (child : Term) (xs : Slice Term)
    (vs : List Term) (s : Cache) :
    countVisits (handler prog d w d.val) d w child xs
      (fun p => p = qualifiedCount (conformsAt (codec w).read
        (call d.val w.val (Composed.layer (codec w) prog d.val d.val))) child xs.val s vs)
      vs s 0 := by
  apply count_loop (handler_exact prog fits d w space d.val) space
  generalize qualifiedCount _ _ _ _ _ = result
  obtain ⟨r,t⟩ := result
  cases r <;> simp [Except.map]

/- Mirror the two loops at the end of Composed::evaluate_inner. The
shape, focus, path, message, ordered values and siblings are resolved
before this adapter runs. Numeric literals are already parsed. -/
namespace Qualified
open RDF.Validation.Composed.Qualified
local notation "Spec" => RDF.Validation.Composed.Qualified.layer

def FitsBlock (b : Block) : Prop :=
  b.others.length ≤ Usize.max ∧ b.values.length < 2 ^ UScalarTy.U64.numBits ∧
  ∀ p ∈ bounds b, p.2 < 2 ^ UScalarTy.U64.numBits

def FitsPlan (plan : Plan) : Prop :=
  ∀ k initial actions checks, plan k = some (initial,actions,checks) →
    (∀ a ∈ actions, small a) ∧ ∀ b ∈ checks, FitsBlock b

private def violation (k : Key) (b : Block) (minimum : Bool) : Violation :=
  let component := if minimum then "QualifiedMinCountConstraintComponent"
    else "QualifiedMaxCountConstraintComponent"
  { shape := k.1, focus := k.2, path := b.path, message := b.message,
    cause := .resource (.iri ("http://www.w3.org/ns/shacl#" ++ component)), value := none }

noncomputable def checkLimits (k : Key) (b : Block) (n : U64) :
    List (Bool × Nat) → Rust Rows
  | [] => .ok []
  | (minimum,x) :: xs => do
    if h : x < 2 ^ UScalarTy.U64.numBits then
      let bad ← constraints.outside minimum n (U64.ofNatCore x h)
      let rest ← checkLimits k b n xs
      .ok (if bad then violation k b minimum :: rest else rest)
    else .fail .panic

theorem bounds_exact (k : Key) (b : Block) (n : U64) (xs : List (Bool × Nat))
    (room : ∀ p ∈ xs, p.2 < 2 ^ UScalarTy.U64.numBits) :
    checkLimits k b n xs ⦃ out => out = boundRows k b n.val xs ⦄ := by
  induction xs with
  | nil => simp [checkLimits,boundRows]
  | cons p xs ih =>
    obtain ⟨minimum,x⟩ := p
    have h : x < 2 ^ UScalarTy.U64.numBits := room _ List.mem_cons_self
    rw [checkLimits,dite_eq_left h]
    apply WP.spec_bind (Constraints.Source.bound_correct minimum n (U64.ofNatCore x h))
    intro bad hit
    rw [U64.ofNatCore_val_eq] at hit
    apply WP.spec_bind (ih (fun p mem => room p (by simp [mem])))
    intro rest eq
    rw [eq,WP.spec_ok]
    cases minimum <;> cases bad <;>
      simp [Constraints.within] at hit <;> simp [boundRows,violation,hit]

/-- Realize the existing continuation proof as a result for the enclosing
handler. The two observations are projections on the same input state. -/
noncomputable def countRun (api : Machine) (d w : Usize) (child : Term) (xs : Slice Term) :
    List Term → Cache → Nat → Rust (Outcome Payload Nat)
  | [],s,n => .ok (.ok n,s)
  | v :: vs,s,n => do
    let check := test api d w v
    let (r,t) ← check.test s child
    match r with
    | .Err e => .ok (.error e,t)
    | .Ok passed =>
      let out ← constraints.qualifies check passed xs t
      let last ← constraints.scan check xs false t
      match out with
      | .Err e => .ok (.error e,last.2)
      | .Ok yes => countRun api d w child xs vs last.2 (if yes then n+1 else n)

private theorem realize (child : Term) (xs : Slice Term) (post : Outcome Payload Nat → Prop)
    (vs : List Term) (s : Cache) (n : Nat)
    (h : countVisits api d w child xs post vs s n) :
    countRun api d w child xs vs s n ⦃ post ⦄ := by
  induction vs generalizing s n with
  | nil => rw [countRun,WP.spec_ok]; exact h
  | cons v vs ih =>
    rw [countVisits,qualifiedStep] at h
    rw [countRun]
    apply WP.spec_bind h
    rintro ⟨r,t⟩ step
    cases r with
    | Err => exact (WP.spec_ok _).mpr step
    | Ok passed =>
      apply WP.spec_bind step
      intro out scan
      apply WP.spec_bind scan
      intro last ok
      cases out with
      | Err => exact (WP.spec_ok _).mpr ok
      | Ok => exact ih _ _ ok

private theorem countRun_exact (law : Session api id errors body) (space : d.val < Usize.max)
    (b : Block) (s : Cache) (h : b.others.length ≤ Usize.max) :
    countRun api d w b.child (Slice.from b.others h) b.values s 0 ⦃ p =>
      p = qualifiedCount (conformsAt (codec w).read (call d.val w.val body))
        b.child b.others s b.values ⦄ := by
  apply realize
  apply count_loop law space
  rw [Slice.from_val]
  generalize qualifiedCount _ _ _ _ _ = p
  obtain ⟨out,t⟩ := p
  cases out <;> simp [Except.map]

private theorem length_ok (f : Cache → Term → Outcome Payload Bool) (s : Cache)
    (vs : List Term) (bs : List Bool) (ok : (collect f s vs).1 = .ok bs) :
    bs.length = vs.length := by
  induction vs generalizing s bs with
  | nil => simp [collect] at ok; simp [← ok]
  | cons v vs ih =>
    rw [collect] at ok
    cases e : f s v with
    | mk out t =>
      rw [e] at ok
      cases out with
      | error => contradiction
      | ok b =>
        cases r : (collect f t vs).1 with
        | error => simp [r,Except.map] at ok
        | ok tail =>
          simp [r,Except.map] at ok
          simp [← ok,ih t tail r]

private theorem capacity (b : Block) (fit : FitsBlock b)
    (f : Term → Cache → Term → Outcome Payload Bool) (s : Cache) (n : Nat)
    (ok : (qualifiedCount f b.child b.others s b.values).1 = .ok n) :
    n < 2 ^ UScalarTy.U64.numBits := by
  let step := fun t v => qualifiedValue (f v) b.child b.others t
  change (collect step s b.values).1.map (fun bs => bs.count true) = .ok n at ok
  cases r : (collect step s b.values).1 with
  | error => simp [r,Except.map] at ok
  | ok bs =>
    simp [r,Except.map] at ok
    rw [← ok]
    exact lt_of_le_of_lt List.count_le_length ((length_ok step s b.values bs r).symm ▸ fit.2.1)

noncomputable def runBlocks (api : Machine) (d w : Usize) (k : Key) (s : Cache)
    (acc : Rows) : List Block → Rust (Outcome Payload Rows)
  | [] => .ok (.ok acc,s)
  | b :: bs => do
    if h : b.others.length ≤ Usize.max then
      let (result,t) ← countRun api d w b.child (Slice.from b.others h) b.values s 0
      match result with
      | .error e => .ok (.error e,t)
      | .ok n =>
        if hn : n < 2 ^ UScalarTy.U64.numBits then
          let more ← checkLimits k b (U64.ofNatCore n hn) (bounds b)
          runBlocks api d w k t (acc ++ more) bs
        else .fail .panic
    else .fail .panic

private theorem blocks_exact (law : Session api id errors body) (space : d.val < Usize.max)
    (k : Key) (s : Cache) (acc : Rows) (xs : List Block) (fits : ∀ b ∈ xs, FitsBlock b) :
    runBlocks api d w k s acc xs ⦃ p =>
      p = prepend acc (blocks (codec w).read (call d.val w.val body) k s xs) ⦄ := by
  induction xs generalizing acc s with
  | nil => simp [runBlocks,prepend,blocks,Except.map]
  | cons b bs ih =>
    have fit := fits b List.mem_cons_self
    rw [runBlocks,dite_eq_left fit.1,blocks]
    apply WP.spec_bind (countRun_exact law space b s fit.1)
    rintro ⟨out,t⟩ eq
    rw [← eq]
    cases out with
    | error => simp [Composed.bind,prepend,Except.map]
    | ok n =>
      have hn := capacity b fit (conformsAt (codec w).read (call d.val w.val body)) s n
        (congrArg Prod.fst eq.symm)
      change (if hh : n < 2 ^ UScalarTy.U64.numBits then do
        let more ← checkLimits k b (U64.ofNatCore n hh) (bounds b)
        runBlocks api d w k t (acc ++ more) bs
        else .fail .panic) ⦃ p => p = prepend acc (Composed.bind
          (blocks (codec w).read (call d.val w.val body) k t bs) fun more u =>
            (.ok (boundRows k b n (bounds b) ++ more),u)) ⦄
      rw [dite_eq_left hn]
      apply WP.spec_bind (bounds_exact k b (U64.ofNatCore n hn) _ fit.2.2)
      intro more same
      rw [U64.ofNatCore_val_eq] at same
      rw [same]
      apply WP.spec_mono (ih t _ (fun x h => fits x (by simp [h])))
      intro result link
      rw [link]
      dsimp only [Composed.bind]
      generalize blocks (codec w).read (call d.val w.val body) k t bs = q
      obtain ⟨r,u⟩ := q
      cases r <;> simp [prepend,Except.map]

noncomputable def handler (plan : Plan) (d w : Usize) : Nat → Machine
  | 0 => memory errors (Spec (codec w) plan d.val 0)
  | n+1 =>
    { memory errors (Spec (codec w) plan d.val (n+1)) with
      inner := fun s k => do
        match plan k with
        | none => .ok (.Err .failed,s)
        | some (initial,xs,checks) =>
          let api := handler plan d w n
          let (result,t) ← loop api d w k.2 s initial xs
          match result with
          | .error e => .ok (.Err e,t)
          | .ok rows =>
            let (out,u) ← runBlocks api d w k t rows checks
            match out with
            | .error e => .ok (.Err e,u)
            | .ok allRows =>
              if h : allRows.length ≤ w.val then
                .ok (.Ok (alloc.vec.Vec.from allRows (by scalar_tac)),u)
              else .ok (.Err .work,u) }

private theorem linked (plan : Plan) (fits : FitsPlan plan) (d w : Usize)
    (space : d.val < Usize.max) (n : Nat) :
    Session (handler plan d w n) id errors (Spec (codec w) plan d.val n) := by
  induction n with
  | zero => rw [handler]; exact session_witness _ _
  | succ n ih =>
    have m := session_witness errors (Spec (codec w) plan d.val (n+1))
    rw [handler]
    refine ⟨m.hit,m.push,m.bill,?_,m.pop,m.put,m.fail⟩
    intro s k
    dsimp only [id]
    rw [RDF.Validation.Composed.Qualified.layer]
    dsimp only
    cases eq : plan k with
    | none => simp [observe]
    | some pair =>
      obtain ⟨initial,xs,checks⟩ := pair
      obtain ⟨ordinary,limits⟩ := fits k _ _ _ eq
      apply WP.spec_bind (loop_exact ih space k.2 s initial xs ordinary)
      intro p same
      rw [same]
      dsimp only [Composed.bind]
      generalize sequenceRows (codec w).read
        (call d.val w.val (Spec (codec w) plan d.val n)) k.2 s xs = q
      obtain ⟨out,t⟩ := q
      cases out with
      | error => simp [prepend,Except.map,observe]
      | ok rows =>
        apply WP.spec_bind (blocks_exact ih space k t (initial ++ rows) checks limits)
        intro r good
        rw [good]
        simp only [prepend,Except.map]
        generalize blocks (codec w).read
          (call d.val w.val (Spec (codec w) plan d.val n)) k t checks = z
        obtain ⟨res,u⟩ := z
        cases res with
        | error => simp [observe]
        | ok extra =>
          by_cases h : (initial ++ rows ++ extra).length ≤ w.val <;>
            simp only [limit,h,↓reduceDIte] <;>
            simp only [List.length_append,Nat.add_assoc] at h <;> simp [observe,codec,h]

/-- The production adapter consumes an ordered list. Compare its full
result, including the first error and final cache, with the graph-derived
order. The index/provider still owes membership, uniqueness and key order. -/
theorem ordered_block_exact (plan : Plan) (fits : FitsPlan plan) (d w : Usize)
    (space : d.val < Usize.max) (fuel : Nat) (k : Key) (s : Cache) (acc : Rows)
    (b : Block) (fit : FitsBlock b) (g : Graph) (disjoint : Bool)
    (key : Term → _root_.String)
    (inj : ∀ a c, a ∈ graphSiblings g k.1 b.child disjoint →
      c ∈ graphSiblings g k.1 b.child disjoint → key a = key c → a = c)
    (members : ∀ x, x ∈ b.others ↔ x ∈ graphSiblings g k.1 b.child disjoint)
    (unique : b.others.Nodup) (sorted : b.others.Pairwise (fun a c => key a ≤ key c)) :
    runBlocks (handler plan d w fuel) d w k s acc [b] ⦃ result =>
      result = prepend acc (blocks (codec w).read
        (call d.val w.val (Spec (codec w) plan d.val fuel)) k s
          [{b with others := orderedSiblings key g k.1 b.child disjoint}]) ⦄ := by
  rw [← orderedSiblings_unique key g k.1 b.child disjoint b.others inj members unique sorted]
  exact blocks_exact (linked plan fits d w space fuel) space k s acc [b] (by simpa using fit)

theorem qualified_root_exact (prog : Plan) (fits : FitsPlan prog) (d w : Usize)
    (space : d.val < Usize.max) (k : Key) :
    budget.evaluate (handler prog d w d.val) empty k d 0#usize w ⦃ p =>
      observe id p = run errors d.val w.val (Spec (codec w) prog d.val d.val) empty k ∧
      Valid (observe id p).1 ∧ Restored empty p.2 w.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono
    (evaluate_exact (linked prog fits d w space d.val) empty k d 0#usize w
      (by simp [empty]; scalar_tac) (by simp [empty]))
  intro p same
  have good := RDF.Validation.Composed.Qualified.safe (codec w) prog d.val empty k (by simp [empty]) (by simp [empty])
  simp only [id] at same
  rw [← same] at good
  exact ⟨same,good⟩

theorem qualified_batch_exact (prog : Plan) (fits : FitsPlan prog) (d w : Usize)
    (space : d.val < Usize.max) (check : Cache → Except Issue Unit)
    {rows : report.Row Violation} {key : Violation → _root_.String} (vec : Vector rows key)
    (gs : Slice (report.Group Term)) (room : (jobs (gs.val.map group)).length ≤ Usize.max)
    (cap : ShaclReport.Source.Fits (stepVisit errors d w (Spec (codec w) prog d.val d.val))
      empty [] (jobs (gs.val.map group))) :
    report.aggregate rows (adapter (handler prog d w d.val) id d w (late check)) gs
      ⟨empty,by simp [Ready,empty]⟩ ⦃ r =>
        view r = expected key (stepVisit errors d w (Spec (codec w) prog d.val d.val))
          check empty (gs.val.map group) ⦄ := by
  exact report_exact (linked prog fits d w space d.val) d w
    (RDF.Validation.Composed.Qualified.framed _ _ _ _) (fun s => by cases h : check s <;> simp [late,h,status])
    vec gs empty rfl room cap

end Qualified

end ComposedSource
