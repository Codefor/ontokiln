import crates.compiler.src.v4_materialize.HeadProof
import crates.compiler.src.v4_materialize.AtomScanProof

/-! The extracted production DFS refines an exhaustive, position-sensitive
join. This proof quantifies over the bucket and output collection adapters. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open RuleBinding RuleBinding.Source MaterializationFilters
open scoped Aeneas

namespace RuleJoin

abbrev Domain := Nat → List Quad
abbrev Endpoints := Slots → Prop

def Binds (start next : Slots) (a : Atom) (row : Quad) : Prop :=
  next.val.length = start.val.length ∧ Exact (envOf start) (envOf next) (coordinates a row)

/-- Exhaustive semantics: witnesses choose one row for each atom in order.
Only the pivot position looks at delta, even if two atoms are identical. -/
def Reaches (domain : Domain) : List Atom → Nat → Slots → Endpoints
  | [], _, start => (· = start)
  | a :: rest, i, start => fun final =>
    ∃ row ∈ domain i, ∃ next, Binds start next a row ∧ Reaches domain rest (i + 1) next final

def Front (domain : Domain) (a : Atom) (rest : List Atom) (i : Nat)
    (start : Slots) (rows : List Quad) : Endpoints :=
  fun final => ∃ row ∈ rows, ∃ next, Binds start next a row ∧ Reaches domain rest (i + 1) next final

def domains (full new : List Quad) (pivot : Usize) : Domain :=
  fun n => if n = pivot.val then new else full

def statusOf : head.Decision → join.Status
  | .Skip | .Emit _ => .Done
  | .UnboundFilter => .UnboundFilter
  | .UnboundHead => .UnboundHead
  | .DefaultInTerm => .DefaultInTerm
  | .InvalidKind => .InvalidKind

def Emitted (h : Atom) (checks : List Entry) (kinds : Slice U8) (reached : Endpoints)
    (quad : Quad) : Prop :=
  ∃ final, reached final ∧ RuleHead.Completed h checks final kinds (.Emit quad)

def Failed (h : Atom) (checks : List Entry) (kinds : Slice U8) (reached : Endpoints)
    (status : join.Status) : Prop :=
  ∃ final d, reached final ∧ RuleHead.Completed h checks final kinds d ∧ statusOf d = status

structure OutputContract {O : Type} (writer : join.Output O) (contains : O → Quad → Prop) : Prop where
  insert : ∀ output quad, writer.emit output quad ⦃ later =>
    ∀ q, contains later q ↔ contains output q ∨ q = quad ⦄

structure ProgramValid (h : Atom) (body : List Atom) (checks : List Entry) (env : Slots) : Prop where
  head : RuleBinding.Source.Valid h env
  atoms : ∀ a ∈ body, RuleBinding.Source.Valid a env
  filters : ∀ f ∈ checks, f.2.val < env.val.length

theorem ProgramValid.resize {h body checks env later}
    (valid : ProgramValid h body checks env) (size : later.val.length = env.val.length) :
    ProgramValid h body checks later := by
  have boundary (a : Atom) (v : RuleBinding.Source.Valid a env) :
      RuleBinding.Source.Valid a later := by
    intro c present
    have ok := v c present
    cases c with
    | Fixed => trivial
    | Var => simpa [bound, size] using ok
  exact ⟨boundary h valid.head, fun a mem => boundary a (valid.atoms a mem),
    fun f mem => by simpa [size] using valid.filters f mem⟩

/-- On success, the result is exactly the old set plus every legally derived
quad and no reachable leaf is erroneous. On failure, there is a witness
for that precise error, and any already emitted quad is still justified. -/
structure Effects {O : Type} (contains : O → Quad → Prop) (old : O)
    (h : Atom) (checks : List Entry) (kinds : Slice U8) (reached : Endpoints)
    (status : join.Status) (out : O) : Prop where
  keeps : ∀ q, contains old q → contains out q
  sound : ∀ q, contains out q → contains old q ∨ Emitted h checks kinds reached q
  complete : status = .Done → ∀ q, Emitted h checks kinds reached q → contains out q
  noError : status = .Done → ∀ e, e ≠ .Done → ¬ Failed h checks kinds reached e
  error : status ≠ .Done → Failed h checks kinds reached status

abbrev Post {O : Type} (contains : O → Quad → Prop) (old : O)
    (h : Atom) (checks : List Entry) (kinds : Slice U8) (reached : Endpoints)
    (env : Slots) (ret : join.Status × Slots × O) : Prop :=
  ret.2.1 = env ∧ Effects contains old h checks kinds reached ret.1 ret.2.2

variable {O : Type} {contains : O → Quad → Prop} {h : Atom}
  {checks : List Entry} {kinds : Slice U8}

/-- The caller can read successful output purely as set membership. -/
theorem Effects.output_iff {old out : O} {r : Endpoints} {t : join.Status}
    (result : Effects contains old h checks kinds r t out) (done : t = .Done) (q : Quad) :
    contains out q ↔ contains old q ∨ Emitted h checks kinds r q :=
  ⟨result.sound q, fun present => present.elim (result.keeps q) (result.complete done q)⟩

theorem Effects.done_iff {old out : O} {r : Endpoints} {t : join.Status}
    (result : Effects contains old h checks kinds r t out) :
    t = .Done ↔ ∀ error, error ≠ .Done → ¬ Failed h checks kinds r error :=
  ⟨result.noError, fun none => Classical.byContradiction (fun no => none t no (result.error no))⟩

private theorem emit_map {r s : Endpoints} (incl : ∀ e, r e → s e) {q : Quad}
    (x : Emitted h checks kinds r q) : Emitted h checks kinds s q :=
  let ⟨e, hr, leaf⟩ := x
  ⟨e, incl e hr, leaf⟩

private theorem fail_map {r s : Endpoints} (incl : ∀ e, r e → s e) {t : join.Status}
    (x : Failed h checks kinds r t) : Failed h checks kinds s t :=
  let ⟨e, d, hr, leaf, eq⟩ := x
  ⟨e, d, incl e hr, leaf, eq⟩

theorem Effects.congrReach {old out : O} {r s : Endpoints} {t : join.Status}
    (eq : ∀ e, r e ↔ s e) (x : Effects contains old h checks kinds r t out) :
    Effects contains old h checks kinds s t out :=
  ⟨x.keeps, fun q got => (x.sound q got).imp_right (emit_map (fun e => (eq e).mp)),
    fun done q reached => x.complete done q (emit_map (fun e => (eq e).mpr) reached),
    fun done err no hit => x.noError done err no (fail_map (fun e => (eq e).mpr) hit),
    fun no => fail_map (fun e => (eq e).mp) (x.error no)⟩

private theorem Effects.empty (out : O) :
    Effects contains out h checks kinds (fun _ => False) .Done out := by
  refine ⟨fun _ => id, fun _ => Or.inl, ?_, ?_, fun no => (no rfl).elim⟩
  · rintro _ _ ⟨_, no, _⟩
    exact no.elim
  · rintro _ _ _ ⟨_, _, no, _⟩
    exact no.elim

private theorem Effects.stop {old out : O} {r s : Endpoints} {t : join.Status}
    (x : Effects contains old h checks kinds r t out) (no : t ≠ .Done) :
    Effects contains old h checks kinds (fun e => r e ∨ s e) t out :=
  ⟨x.keeps, fun q got => (x.sound q got).imp_right (emit_map (fun _ => Or.inl)),
    fun done => (no done).elim, fun done => (no done).elim,
    fun _ => fail_map (fun _ => Or.inl) (x.error no)⟩

private theorem Effects.next {old mid out : O} {r s : Endpoints} {t : join.Status}
    (x : Effects contains old h checks kinds r .Done mid)
    (y : Effects contains mid h checks kinds s t out) :
    Effects contains old h checks kinds (fun e => r e ∨ s e) t out := by
  refine ⟨fun q a => y.keeps q (x.keeps q a), ?_, ?_, ?_, ?_⟩
  · intro q got
    rcases y.sound q got with present | fresh
    · exact (x.sound q present).imp_right (emit_map (fun _ => Or.inl))
    · exact .inr (emit_map (fun _ => Or.inr) fresh)
  · rintro done q ⟨endEnv, source | source, leaf⟩
    · exact y.keeps q (x.complete rfl q ⟨endEnv, source, leaf⟩)
    · exact y.complete done q ⟨endEnv, source, leaf⟩
  · rintro done e no ⟨endEnv, dec, source | source, leaf, eq⟩
    · exact x.noError rfl e no ⟨endEnv, dec, source, leaf, eq⟩
    · exact y.noError done e no ⟨endEnv, dec, source, leaf, eq⟩
  · intro no
    exact fail_map (fun _ => Or.inr) (y.error no)

private theorem Effects.leaf (before : O) (env : Slots) (d : head.Decision)
    (found : RuleHead.Completed h checks env kinds d) (after : O)
    (written : ∀ q, contains after q ↔ contains before q ∨ d = .Emit q) :
    Effects contains before h checks kinds (· = env) (statusOf d) after := by
  refine ⟨fun q mem => (written q).mpr (.inl mem), ?_, ?_, ?_, ?_⟩
  · intro q got
    apply (written q).mp at got
    refine got.imp_right ?_
    intro eq
    exact ⟨env, rfl, eq ▸ found⟩
  · rintro _ q ⟨_, rfl, leaf⟩
    exact (written q).mpr (.inr (RuleHead.completed_unique found leaf))
  · rintro done t no ⟨_, d', rfl, leaf, eq⟩
    have same := RuleHead.completed_unique found leaf
    exact no (eq.symm.trans ((congrArg statusOf same).symm.trans done))
  · intro _
    exact ⟨env, d, rfl, found, rfl⟩

private theorem uniqueBind {s a b : Slots} {atom : Atom} {q : Quad}
    (x : Binds s a atom q) (y : Binds s b atom q) : a = b :=
  slots_eq (x.1.trans y.1.symm) (exact_unique x.2 y.2)

private theorem front_nil (domain : Domain) (a : Atom) (tail : List Atom) (i : Nat)
    (s : Slots) (f : Slots) : Front domain a tail i s [] f ↔ False := by simp [Front]

private theorem front_cons (domain : Domain) (a : Atom) (tail : List Atom) (i : Nat)
    (s : Slots) (q : Quad) (rows : List Quad) (chosen : Endpoints)
    (found : ∀ f, (∃ next, Binds s next a q ∧ Reaches domain tail (i+1) next f) ↔ chosen f)
    (f : Slots) : Front domain a tail i s (q :: rows) f ↔
      chosen f ∨ Front domain a tail i s rows f := by
  constructor
  · rintro ⟨row, mem, next, binds, reach⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact .inl ((found f).mp ⟨next, binds, reach⟩)
    · exact .inr ⟨row, later, next, binds, reach⟩
  · rintro (current | ⟨row, mem, next, binds, reach⟩)
    · obtain ⟨next, binds, reach⟩ := (found f).mpr current
      exact ⟨q, List.mem_cons_self, next, binds, reach⟩
    · exact ⟨row, List.mem_cons_of_mem _ mem, next, binds, reach⟩


def RemainingPivots (all delta : List Quad) (body : List Atom) (start : Nat) (env : Slots) :
    Endpoints := fun final =>
  ∃ pivot : Usize, start ≤ pivot.val ∧ pivot.val < body.length ∧
    Reaches (domains all delta pivot) body 0 env final

section Extracted

variable {S P : Type} {m : relation.BucketStore S U32} {n : relation.BucketStore P RuleRelation.Pair}
    {writer : join.Output O}

private abbrev nextCandidate :=
  candidates.Candidates.Insts.CoreIterTraitsIteratorIteratorSharedAArrayU324.next

private theorem loop_correct (h : Atom) (body : Slice Atom) (fs : Slice Entry)
    (index pivot : Usize) (env : Slots) (all delta : relation.IndexedRelation S P)
    (kinds : Slice U8) (before : O) (atom : Atom) (cur : RuleCandidates.Cursor)
    (valid : RuleBinding.Source.Valid atom env) (inBounds : RuleCandidates.Valid cur.rows cur.index)
    (descend : ∀ mid output, mid.val.length = env.val.length →
      (do
        let i ← index + 1#usize
        join.evaluate m n writer h body fs i pivot mid all delta kinds output) ⦃ ret =>
          Post contains output h fs.val kinds
            (Reaches (domains all.rows.val delta.rows.val pivot) (body.val.drop (index.val + 1))
              (index.val + 1) mid) mid ret ⦄) :
    join.evaluate_loop m n writer h body fs index pivot env all delta kinds before
      atom cur.rows cur.index cur.cursor ⦃ ret =>
      Post contains before h fs.val kinds
        (Front (domains all.rows.val delta.rows.val pivot) atom (body.val.drop (index.val + 1))
          index.val env (RuleCandidates.pending cur)) env ret ⦄ := by
  let domain := domains all.rows.val delta.rows.val pivot
  let suffix := body.val.drop (index.val + 1)
  have recursor : ({ rows := cur.rows, index := cur.index, cursor := cur.cursor } :
      RuleCandidates.Cursor) = cur := by cases cur; rfl
  rw [join.evaluate_loop.eq_def, recursor]
  apply Aeneas.Std.WP.spec_bind (RuleCandidates.next_correct cur inBounds)
  rintro ⟨item, afterCur⟩ ⟨sameRows, sameIdx, pending⟩
  cases item with
  | none =>
    change RuleCandidates.pending cur = [] at pending
    change (Result.ok (join.Status.Done, env, before)) ⦃ _ ⦄
    rw [Aeneas.Std.WP.spec_ok, pending]
    exact ⟨rfl, (Effects.empty before).congrReach (fun f => (front_nil domain atom suffix index.val env f).symm)⟩
  | some q =>
    change RuleCandidates.pending cur = q :: RuleCandidates.pending afterCur at pending
    rw [pending]
    apply Aeneas.Std.WP.spec_bind
      (Aeneas.Std.WP.spec_and (bind_atom_correct atom q env valid) (bind_frame atom q env valid))
    rintro ⟨⟨accepted, trail⟩, mid⟩ ⟨matched, safeTrail, size, restores⟩
    let restReach := Front domain atom suffix index.val env (RuleCandidates.pending afterCur)
    have inv : RuleCandidates.Valid afterCur.rows afterCur.index := by rwa [sameRows, sameIdx]
    let resume (status : join.Status) (restored : Slots) (output : O) :=
      match status with
      | .Done =>
        join.evaluate_loop m n writer h body fs index pivot restored all delta kinds
          output atom afterCur.rows afterCur.index afterCur.cursor
      | .UnboundFilter => Result.ok (join.Status.UnboundFilter, restored, output)
      | .UnboundHead => Result.ok (join.Status.UnboundHead, restored, output)
      | .DefaultInTerm => Result.ok (join.Status.DefaultInTerm, restored, output)
      | .InvalidKind => Result.ok (join.Status.InvalidKind, restored, output)
    have branch (chosen : Endpoints)
        (possibilities : ∀ f, (∃ next, Binds env next atom q ∧
          Reaches domain suffix (index.val+1) next f) ↔ chosen f)
        (status : join.Status) (output : O) (eff : Effects contains before h fs.val kinds chosen status output) :
        (do
          let restored ← binding.undo trail mid
          resume status restored output) ⦃ ret =>
            Post contains before h fs.val kinds
              (Front domain atom suffix index.val env (q :: RuleCandidates.pending afterCur)) env ret ⦄ := by
      apply Aeneas.Std.WP.spec_bind (undo_correct trail mid safeTrail)
      rintro restored ⟨restSize, masked⟩
      have eq : restored = env := slots_eq (restSize.trans size) (masked.trans restores)
      subst restored
      have splitReach (f : Slots) :
          chosen f ∨ restReach f ↔ Front domain atom suffix index.val env
            (q :: RuleCandidates.pending afterCur) f :=
        (front_cons domain atom suffix index.val env q _ chosen possibilities f).symm
      have finished (error : join.Status) (he : status = error) (no : error ≠ .Done) :
          Post contains before h fs.val kinds
            (Front domain atom suffix index.val env (q :: RuleCandidates.pending afterCur))
            env (error, env, output) := by
        subst status
        exact ⟨rfl, (eff.stop (s := restReach) no).congrReach splitReach⟩
      dsimp only [resume]
      cases status with
      | Done =>
        apply Aeneas.Std.WP.spec_mono (loop_correct h body fs index pivot env all delta kinds output
          atom afterCur valid inv descend)
        rintro ⟨status, restored, answer⟩ ⟨eq, summary⟩
        exact ⟨eq, (eff.next summary).congrReach splitReach⟩
      | UnboundFilter => exact (Aeneas.Std.WP.spec_ok _).mpr (finished _ rfl (by intro eq; cases eq))
      | UnboundHead => exact (Aeneas.Std.WP.spec_ok _).mpr (finished _ rfl (by intro eq; cases eq))
      | DefaultInTerm => exact (Aeneas.Std.WP.spec_ok _).mpr (finished _ rfl (by intro eq; cases eq))
      | InvalidKind => exact (Aeneas.Std.WP.spec_ok _).mpr (finished _ rfl (by intro eq; cases eq))
    let child := do
      let i ← index + 1#usize
      join.evaluate m n writer h body fs i pivot mid all delta kinds before
    change (do
      let (env2, output, status) ←
        if accepted = true then do
          let i ← index + 1#usize
          let (status, envAfter, output) ← join.evaluate m n writer h body fs i pivot mid
            all delta kinds before
          Result.ok (envAfter, output, status)
        else Result.ok (mid, before, join.Status.Done)
      let restored ← binding.undo trail env2
      resume status restored output) ⦃ _ ⦄
    cases accepted with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Aeneas.Std.bind_ok]
      refine branch (fun _ => False) ?_ .Done before (Effects.empty before)
      intro f
      constructor
      · rintro ⟨next, binds, _⟩
        have yes : Unifiable (envOf env) (coordinates atom q) := ⟨envOf next, binds.2.1, binds.2.2.1⟩
        exact Bool.false_ne_true (matched.1.mpr yes)
      · exact False.elim
    | true =>
      have binds : Binds env mid atom q := ⟨size, matched.2 rfl⟩
      have unique (f : Slots) :
          (∃ next, Binds env next atom q ∧ Reaches domain suffix (index.val + 1) next f) ↔
          Reaches domain suffix (index.val+1) mid f := by
        constructor
        · rintro ⟨next, satisfied, further⟩
          simpa only [uniqueBind satisfied binds] using further
        · exact fun further => ⟨mid, binds, further⟩
      simp only [ite_true]
      let input := index + 1#usize
      let call := fun i => join.evaluate m n writer h body fs i pivot mid all delta kinds before
      let rearrange (r : join.Status × Slots × O) : Slots × O × join.Status := (r.2.1, r.2.2, r.1)
      let afterJoin (r : Slots × O × join.Status) :=
        Aeneas.Std.bind (binding.undo trail r.1) (fun restored => resume r.2.2 restored r.2.1)
      have reassociate :
          Aeneas.Std.bind (Aeneas.Std.bind input (fun i =>
            Aeneas.Std.bind (call i) (fun r => Result.ok (rearrange r)))) afterJoin =
          Aeneas.Std.bind child (fun r => afterJoin (rearrange r)) := by
        change _ = Aeneas.Std.bind (Aeneas.Std.bind input call) _
        simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      change (Aeneas.Std.bind (Aeneas.Std.bind input (fun i =>
        Aeneas.Std.bind (call i) (fun r => Result.ok (rearrange r)))) afterJoin) ⦃ _ ⦄
      rw [reassociate]
      apply Aeneas.Std.WP.spec_bind (descend mid before size)
      rintro ⟨status, envAfter, output⟩ ⟨same, summary⟩
      change envAfter = mid at same
      subst envAfter
      exact branch _ unique status output summary
termination_by (RuleCandidates.pending cur).length
decreasing_by
  rw [pending]
  simp

set_option maxHeartbeats 1200000 in
/-- The same Rust DFS called by materialization, with its real pattern lookup,
candidate cursor, unification, rollback, recursion and leaf evaluation.
The proof assumes well-formed variable slots, valid maintained indices and
the declared lookup/output laws. It does not require a cap on body length. -/
theorem evaluate_readable {singles : S → U32 → List Nat}
    {pairs : P → RuleRelation.Pair → List Nat}
    (singleLaws : RuleRelation.StoreContract m singles) (pairLaws : RuleRelation.StoreContract n pairs)
    (store : OutputContract writer contains) (h : Atom) (body : Slice Atom) (fs : Slice Entry)
    (pivot : Usize) (all delta : relation.IndexedRelation S P) (kinds : Slice U8)
    (allValid : RuleRelation.Readable singles pairs all)
    (deltaValid : RuleRelation.Readable singles pairs delta)
    (index : Usize) (env : Slots) (before : O) (indexValid : index.val ≤ body.val.length)
    (program : ProgramValid h body.val fs.val env) :
    join.evaluate m n writer h body fs index pivot env all delta kinds before ⦃ ret =>
      Post contains before h fs.val kinds
        (Reaches (domains all.rows.val delta.rows.val pivot) (body.val.drop index.val) index.val env)
        env ret ⦄ := by
  rw [join.evaluate.eq_def]
  dsimp only
  split
  · rename_i atEnd
    have len : index.val = body.val.length := by scalar_tac
    rw [List.drop_of_length_le (by omega)]
    apply Aeneas.Std.WP.spec_bind (RuleHead.evaluate_correct h fs env kinds program.head program.filters)
    intro d verified
    have noEmit (no : ∀ q, d ≠ .Emit q) :
        Post contains before h fs.val kinds (· = env) env (statusOf d, env, before) :=
      ⟨rfl, Effects.leaf before env d verified before (fun q => by simp [no q])⟩
    cases d with
    | Emit quad =>
      apply Aeneas.Std.WP.spec_bind (store.insert before quad)
      intro out written
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨rfl, Effects.leaf before env (.Emit quad) verified out
        (fun q => (written q).trans (or_congr Iff.rfl (by simp [eq_comm])))⟩
    | Skip | UnboundFilter | UnboundHead | DefaultInTerm | InvalidKind =>
      exact (Aeneas.Std.WP.spec_ok _).mpr (noEmit (by intro q eq; cases eq))
  · rename_i notEnd
    have inside : index.val < body.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec body index inside)
    intro atom actual
    rw [← actual]
    have valid := program.atoms atom (actual ▸ List.getElem_mem inside)
    apply Aeneas.Std.WP.spec_bind (atom_pattern_correct atom env valid)
    intro pat resolved
    let selectedRel := if index = pivot then delta else all
    have chooses : (if index = pivot then Result.ok delta else Result.ok all) ⦃ r => r = selectedRel ⦄ := by
      by_cases eq : index = pivot <;> simp [selectedRel, eq]
    have selectedValid : RuleRelation.Readable singles pairs selectedRel := by
      by_cases eq : index = pivot <;> simp [selectedRel, eq, deltaValid, allValid]
    let domain := domains all.rows.val delta.rows.val pivot
    have fullDomain : selectedRel.rows.val = domain index.val := by
      by_cases eq : index = pivot
      · simp [selectedRel, domain, domains, eq]
      · have natNe : index.val ≠ pivot.val := fun e => eq ((UScalar.eq_equiv _ _).mpr e)
        simp [selectedRel, domain, domains, eq, natNe]
    apply Aeneas.Std.WP.spec_bind chooses
    rintro _ rfl
    apply Aeneas.Std.WP.spec_bind (RuleRelation.candidates_readable singleLaws pairLaws selectedRel pat selectedValid)
    rintro cur ⟨sameRows, start, cursorValid, adequate⟩
    have descend (mid : Slots) (output : O) (size : mid.val.length = env.val.length) :
        (do
          let i ← index + 1#usize
          join.evaluate m n writer h body fs i pivot mid all delta kinds output) ⦃ ret =>
            Post contains output h fs.val kinds
              (Reaches domain (body.val.drop (index.val + 1)) (index.val + 1) mid) mid ret ⦄ := by
      step as ⟨i, next⟩
      rw [← next]
      exact evaluate_readable singleLaws pairLaws store h body fs pivot all delta kinds allValid deltaValid
        i mid output (by omega) (program.resize size)
    apply Aeneas.Std.WP.spec_mono (loop_correct h body fs index pivot env all delta kinds before atom
      cur valid cursorValid descend)
    rintro ⟨status, restored, output⟩ ⟨restoredEq, info⟩
    refine ⟨restoredEq, info.congrReach ?_⟩
    intro final
    change Front domain atom (body.val.drop (index.val + 1)) index.val env (RuleCandidates.pending cur) final ↔
      Front domain atom (body.val.drop (index.val + 1)) index.val env (domain index.val) final
    have same : cur.rows.val = domain index.val := sameRows.trans fullDomain
    have pending : RuleCandidates.pending cur = RuleCandidates.selected cur.rows cur.index := by
      simp [RuleCandidates.pending, start]
    rw [pending]
    constructor
    · rintro ⟨row, mem, mid, binds, found⟩
      exact ⟨row, same ▸ AtomScan.selected_subset cur.rows cur.index cursorValid mem, mid, binds, found⟩
    · rintro ⟨row, mem, mid, binds, found⟩
      have witness : Unifiable (envOf env) (coordinates atom row) :=
        ⟨envOf mid, binds.2.1, binds.2.2.1⟩
      exact ⟨row, adequate row (fullDomain.symm ▸ mem)
        (AtomScan.unifiable_follows pat atom row env resolved witness), mid, binds, found⟩
termination_by body.val.length - index.val
decreasing_by scalar_decr_tac

theorem evaluate_correct {singles : S → U32 → List Nat}
    {pairs : P → RuleRelation.Pair → List Nat}
    (singleLaws : RuleRelation.StoreContract m singles) (pairLaws : RuleRelation.StoreContract n pairs)
    (store : OutputContract writer contains) (h : Atom) (body : Slice Atom) (fs : Slice Entry)
    (pivot : Usize) (all delta : relation.IndexedRelation S P) (kinds : Slice U8)
    (allValid : RuleRelation.WellIndexed singles pairs all)
    (deltaValid : RuleRelation.WellIndexed singles pairs delta)
    (index : Usize) (env : Slots) (before : O) (indexValid : index.val ≤ body.val.length)
    (program : ProgramValid h body.val fs.val env) :
    join.evaluate m n writer h body fs index pivot env all delta kinds before ⦃ ret =>
      Post contains before h fs.val kinds
        (Reaches (domains all.rows.val delta.rows.val pivot) (body.val.drop index.val) index.val env)
        env ret ⦄ := by
  exact evaluate_readable singleLaws pairLaws store h body fs pivot all delta kinds
    (allValid.for_plan _) (deltaValid.for_plan _) index env before indexValid program

/-- info: 'RuleJoin.evaluate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evaluate_correct

/-- Every completed path, including one ending in an error, must bind the
row at the designated pivot. No assumption about the earlier joins is needed. -/
private theorem pivot_witness (domain : Domain) (atoms : List Atom) (i k : Nat)
    (s f : Slots) (a : Atom) (atK : atoms[k]? = some a) (r : Reaches domain atoms i s f) :
    ∃ q ∈ domain (i+k), ∃ u v, Binds u v a q := by
  induction atoms generalizing i k s with
  | nil => simp at atK
  | cons b rest ih =>
    obtain ⟨q, mem, mid, binds, more⟩ := r
    cases k with
    | zero =>
      simp at atK
      subst b
      exact ⟨q, mem, s, mid, binds⟩
    | succ k =>
      rw [show i + (k+1) = i+1+k by omega]
      exact ih (i+1) k mid (by simpa using atK) more

private theorem active_correct {singles : S → U32 → List Nat} {pairs : P → RuleRelation.Pair → List Nat}
    (singleLaws : RuleRelation.StoreContract m singles)
    (delta : relation.IndexedRelation S P) (valid : RuleRelation.Readable singles pairs delta)
    (atom : Atom) :
    join.active m n (atCell atom 2) delta ⦃ yes =>
      yes = false → ∀ q ∈ delta.rows.val, ∀ s t, ¬ Binds s t atom q ⦄ := by
  cases eq : atCell atom 2 with
  | Var => simp [join.active]
  | Fixed p =>
    simp only [join.active, relation.IndexedRelation.predicate_count, Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (singleLaws.lookup_ok delta.by_p p)
    intro ids read
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.WP.spec_ok]
    intro no q present s t binds
    have coord : (decode (atCell atom 2), MaterializationBucket.field q 2) ∈ coordinates atom q := by
      apply List.mem_iff_getElem?.mpr
      refine ⟨2, List.getElem?_zip_eq_some.mpr ?_⟩
      simp [atCell, MaterializationBucket.field]
    have matchesP := binds.2.2.1 _ coord
    rw [eq] at matchesP
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp present
    have mem := (RuleRelation.expected_mem RuleRelation.p p delta.rows.val j).mpr
      ⟨q, hj, Eq.symm matchesP⟩
    rw [← valid.1 p, ← read] at mem
    have pos : 0 < ids.val.length := by
      simpa using List.length_pos_of_mem mem
    scalar_tac

/-- The extracted fast path refines precisely the same exhaustive join as DFS. -/
theorem evaluate_pivot_readable {singles : S → U32 → List Nat} {pairs : P → RuleRelation.Pair → List Nat}
    (singleLaws : RuleRelation.StoreContract m singles) (pairLaws : RuleRelation.StoreContract n pairs)
    (store : OutputContract writer contains) (h : Atom) (body : Slice Atom) (fs : Slice Entry)
    (env : Slots) (all delta : relation.IndexedRelation S P) (kinds : Slice U8) (before : O)
    (allValid : RuleRelation.Readable singles pairs all)
    (deltaValid : RuleRelation.Readable singles pairs delta)
    (program : ProgramValid h body.val fs.val env) (pivot : Usize) (inside : pivot.val < body.val.length) :
    join.evaluate_pivot m n writer h body fs pivot env all delta kinds before ⦃ ret =>
      Post contains before h fs.val kinds
        (Reaches (domains all.rows.val delta.rows.val pivot) body.val 0 env) env ret ⦄ := by
  unfold join.evaluate_pivot
  apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec body pivot inside)
  intro atom actual
  have cell : Aeneas.Std.Array.index_usize atom 2#usize = .ok (atCell atom 2) := by
    simp [Aeneas.Std.Array.index_usize, atCell]
  simp only [cell, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (active_correct (n := n) singleLaws delta deltaValid atom)
  intro yes impossible
  cases yes with
  | true =>
    have zero : (0#usize).val = 0 := by decide
    simpa only [ite_true, zero, List.drop_zero] using
      (evaluate_readable singleLaws pairLaws store h body fs pivot all delta kinds allValid deltaValid
        0#usize env before (by scalar_tac) program)
  | false =>
    simp only [Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok]
    refine ⟨rfl, (Effects.empty before).congrReach ?_⟩
    intro final
    refine ⟨False.elim, fun reached => ?_⟩
    have atK : body.val[pivot.val]? = some atom := by rw [List.getElem?_eq_getElem inside, actual]
    obtain ⟨q, mem, u, v, binds⟩ := pivot_witness _ _ 0 pivot.val _ _ atom atK reached
    exact impossible rfl q (by simpa [domains] using mem) u v binds

theorem evaluate_pivot_correct {singles : S → U32 → List Nat} {pairs : P → RuleRelation.Pair → List Nat}
    (singleLaws : RuleRelation.StoreContract m singles) (pairLaws : RuleRelation.StoreContract n pairs)
    (store : OutputContract writer contains) (h : Atom) (body : Slice Atom) (fs : Slice Entry)
    (env : Slots) (all delta : relation.IndexedRelation S P) (kinds : Slice U8) (before : O)
    (allValid : RuleRelation.WellIndexed singles pairs all)
    (deltaValid : RuleRelation.WellIndexed singles pairs delta)
    (program : ProgramValid h body.val fs.val env) (pivot : Usize) (inside : pivot.val < body.val.length) :
    join.evaluate_pivot m n writer h body fs pivot env all delta kinds before ⦃ ret =>
      Post contains before h fs.val kinds
        (Reaches (domains all.rows.val delta.rows.val pivot) body.val 0 env) env ret ⦄ := by
  exact evaluate_pivot_readable singleLaws pairLaws store h body fs env all delta kinds before
    (allValid.for_plan _) (deltaValid.for_plan _) program pivot inside

/-- Actual enumeration of pivot positions, separately from the outer fixpoint. -/
theorem all_pivots_loop_correct {singles : S → U32 → List Nat} {pairs : P → RuleRelation.Pair → List Nat}
    (singleLaws : RuleRelation.StoreContract m singles) (pairLaws : RuleRelation.StoreContract n pairs)
    (store : OutputContract writer contains) (h : Atom) (body : Slice Atom) (fs : Slice Entry)
    (env : Slots) (all delta : relation.IndexedRelation S P) (kinds : Slice U8) (before : O)
    (allValid : RuleRelation.Readable singles pairs all)
    (deltaValid : RuleRelation.Readable singles pairs delta)
    (program : ProgramValid h body.val fs.val env) (pivot : Usize) :
    join.all_pivots_loop m n writer h body fs env all delta kinds before pivot ⦃ ret =>
      Post contains before h fs.val kinds
        (RemainingPivots all.rows.val delta.rows.val body.val pivot.val env) env ret ⦄ := by
  rw [join.all_pivots_loop.eq_def]
  dsimp only
  split
  · rename_i more
    have inside : pivot.val < body.val.length := by scalar_tac
    apply Aeneas.Std.WP.spec_bind
      (evaluate_pivot_readable singleLaws pairLaws store h body fs env all delta kinds before
        allValid deltaValid program pivot inside)
    rintro ⟨status, restored, output⟩ ⟨returned, eff⟩
    change restored = env at returned
    subst restored
    let rest := RemainingPivots all.rows.val delta.rows.val body.val (pivot.val+1) env
    have reach (f : Slots) :
        Reaches (domains all.rows.val delta.rows.val pivot) body.val 0 env f ∨ rest f ↔
          RemainingPivots all.rows.val delta.rows.val body.val pivot.val env f := by
      constructor
      · rintro (now | ⟨later, after, fits, eventually⟩)
        · exact ⟨pivot, Nat.le_refl _, inside, now⟩
        · exact ⟨later, by omega, fits, eventually⟩
      · rintro ⟨p, fromHere, fits, witness⟩
        by_cases same : p = pivot
        · exact .inl (same ▸ witness)
        · have diff : p.val ≠ pivot.val := fun eq => same ((UScalar.eq_equiv _ _).mpr eq)
          exact .inr ⟨p, by omega, fits, witness⟩
    have failure (e : join.Status) (eq : status = e) (no : e ≠ .Done) :
        Post contains before h fs.val kinds
          (RemainingPivots all.rows.val delta.rows.val body.val pivot.val env) env (e, env, output) := by
      subst status
      exact ⟨rfl, (eff.stop (s := rest) no).congrReach reach⟩
    cases status with
    | Done =>
      step as ⟨later, next⟩
      apply Aeneas.Std.WP.spec_mono
        (all_pivots_loop_correct singleLaws pairLaws store h body fs env all delta kinds output
          allValid deltaValid program later)
      rintro ⟨status, restored, out⟩ ⟨eq, info⟩
      rw [next] at info
      exact ⟨eq, (eff.next info).congrReach reach⟩
    | UnboundFilter | UnboundHead | DefaultInTerm | InvalidKind =>
      exact (Aeneas.Std.WP.spec_ok _).mpr (failure _ rfl (by intro eq; cases eq))
  · rename_i past
    rw [Aeneas.Std.WP.spec_ok]
    refine ⟨rfl, (Effects.empty before).congrReach ?_⟩
    intro final
    constructor
    · exact False.elim
    · rintro ⟨pivot', later, inside, _⟩
      scalar_tac
termination_by body.val.length - pivot.val
decreasing_by scalar_decr_tac

end Extracted

end RuleJoin
