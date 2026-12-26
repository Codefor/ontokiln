import src.engine.Cost
import crates.compiler.src.v4_materialize.FrontierProof
import crates.compiler.src.v4_materialize.RoundProof
import Mathlib.Data.List.Perm.Subperm

/-! Refinement and termination of the production Rust outer fixpoint. The
universe is a finiteness/capacity witness, not a fuel argument passed to Rust. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleBinding.Source (Quad)
open RuleRelation (Pair StoreContract WellIndexed)
open RuleRound (Ready ReadyDelta Rejected RejectedDelta ValidRule)
open RuleFrontier (FactsContract Fresh Rows)

namespace RuleSaturation

/-- Closure under every concrete rule grounding with premises in the set. -/
def Closed (p : List Program) (kinds : Slice U8) (facts : Quad → Prop) : Prop :=
  ∀ body : List Quad, (∀ q ∈ body, facts q) → ∀ h, Ready p kinds body h → facts h

/-- Result-level specification independent of delta, counters and indexing. -/
structure Least (p : List Program) (kinds : Slice U8) (seed result : List Quad) : Prop where
  seeds : seed ⊆ result
  closed : Closed p kinds (· ∈ result)
  minimum : ∀ facts, Closed p kinds facts → (∀ q ∈ seed, facts q) → ∀ q ∈ result, facts q

/-- An error points to a grounding at a sound intermediate state. The
witness is not allowed to use arbitrary facts from the capacity universe. -/
def Failure (p : List Program) (kinds : Slice U8) (seed domain : List Quad) (status : join.Status) : Prop :=
  ∃ rows : List Quad, rows ⊆ domain ∧
    (∀ facts, Closed p kinds facts → (∀ q ∈ seed, facts q) → ∀ q ∈ rows, facts q) ∧
    Rejected p kinds rows status

structure Completion (p : List Program) (kinds : Slice U8)
    (seed domain : List Quad) (status : join.Status) (inferred : List Quad) : Prop where
  least : status = .Done → Least p kinds seed (seed ++ inferred)
  error : status ≠ .Done → Failure p kinds seed domain status

variable {I F S P : Type} {api : frontier.FactSet F I}
  {members : F → Quad → Prop} {pending : I → List Quad}
  {m : relation.BucketStore S U32} {n : relation.BucketStore P Pair}
  {one : S → U32 → List Nat} {two : P → Pair → List Nat}

def live (all : relation.IndexedRelation S P) (delta : Option (relation.IndexedRelation S P)) :
    relation.IndexedRelation S P := delta.getD all

structure Invariant (plan : index_plan.Plan) (members : F → Quad → Prop)
    (one : S → U32 → List Nat) (two : P → Pair → List Nat)
    (domain seed previous : List Quad) (p : List Program) (kinds : Slice U8)
    (known : F) (all : relation.IndexedRelation S P) (inferred : Rows)
    (delta : Option (relation.IndexedRelation S P)) : Prop where
  agrees : ∀ q, members known q ↔ q ∈ all.rows.val
  indexed : RuleRelation.Indexed one two plan all
  delta_indexed : RuleRelation.Indexed one two plan (live all delta)
  delta_eq : ∀ q, q ∈ (live all delta).rows.val ↔ q ∈ all.rows.val ∧ q ∉ previous
  unique : all.rows.val.Nodup
  bounded : all.rows.val ⊆ domain
  log_eq : all.rows.val = seed ++ inferred.val
  processed : ∀ q, Ready p kinds previous q → q ∈ all.rows.val
  sound : ∀ facts, Closed p kinds facts → (∀ q ∈ seed, facts q) → ∀ q ∈ all.rows.val, facts q

private theorem fresh_facts {known next : List Quad} {emitted : Quad → Prop}
    (oldUnique : known.Nodup) (spec : Fresh (· ∈ known) emitted next) :
    (known ++ next).Nodup := by
  refine List.nodup_append.mpr ⟨oldUnique, spec.nodup, ?_⟩
  intro a ha b hb eq
  subst b
  exact ((spec.mem a).mp hb).2 ha

private theorem append_fresh {all items : List Quad} {out : Quad → Prop}
    (fresh : Fresh (· ∈ all) out items) (q : Quad) :
    q ∈ all ++ items ↔ q ∈ all ∨ out q := by
  classical
  rw [List.mem_append, fresh.mem]; tauto

set_option maxHeartbeats 1800000 in
/-- No fuel or cutoff is added to Rust. The recursive proof uses strictly
more known facts on every continuing iteration. A rejected rule exits Rust
with an error status; only successful executions claim the least closure. -/
theorem close_loop_checked (plan : index_plan.Plan) (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (program : Slice Program) (kinds : Slice U8) (valid : ∀ r ∈ program.val, ValidRule r)
    (domain seed previous : List Quad) (capacity : domain.length ≤ Usize.max)
    (heads : ∀ q, Ready program.val kinds domain q → q ∈ domain)
    (known : F) (all : relation.IndexedRelation S P) (inferred : Rows)
    (delta : Option (relation.IndexedRelation S P)) (rounds evaluations : Usize)
    (inv : Invariant plan members one two domain seed previous program.val kinds known all inferred delta) :
    saturation.close_loop api m n program kinds known all plan inferred delta rounds evaluations ⦃ r =>
      Completion program.val kinds seed domain r.1 r.2.1.val ∧
      (RuleRound.Clean program.val kinds previous → r.1 = .Done →
        RuleRound.Clean program.val kinds (seed ++ r.2.1.val) ∧ (seed ++ r.2.1.val).Nodup) ∧
      r.2.2.1.val + inferred.val.length ≤ rounds.val + r.2.1.val.length + 1 ⦄ := by
  rw [saturation.close_loop.eq_def]
  simp only [lift, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind facts.empty
  intro empty noMembers
  have inc : (live all delta).rows.val ⊆ all.rows.val :=
    fun q hm => ((inv.delta_eq q).mp hm).1
  have calls : (match delta with
    | none => do
      let (status, out, stats) ← saturation.round m n api.joinOutputInst
        program all all kinds empty evaluations
      Result.ok (stats, out, status)
    | some front => do
      let (status, out, stats) ← saturation.round m n api.joinOutputInst
        program all front kinds empty evaluations
      Result.ok (stats, out, status)) ⦃ r =>
      (r.2.2 = .Done → ∀ q, members r.2.1 q ↔
        ReadyDelta program.val kinds all.rows.val (live all delta).rows.val q) ∧
      (r.2.2 ≠ .Done → RejectedDelta program.val kinds all.rows.val (live all delta).rows.val r.2.2) ∧
      (r.2.2 = .Done → ∀ e, e ≠ .Done →
        ¬ RejectedDelta program.val kinds all.rows.val (live all delta).rows.val e) ⦄ := by
    have round := RuleRound.round_readable single pair facts.output program all (live all delta)
      kinds empty inv.indexed.readable inv.delta_indexed.readable inc valid evaluations
    cases delta with
    | none =>
      apply Aeneas.Std.WP.spec_bind round
      rintro ⟨status, out, stats⟩ ⟨eff, fault, clean⟩
      change (Result.ok (stats, out, status)) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      refine ⟨?_, fault, clean⟩
      intro ok q
      simpa [noMembers q] using eff ok q
    | some front =>
      apply Aeneas.Std.WP.spec_bind round
      rintro ⟨status, out, stats⟩ ⟨eff, fault, clean⟩
      change (Result.ok (stats, out, status)) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      refine ⟨?_, fault, clean⟩
      intro ok q
      simpa [noMembers q] using eff ok q
  apply Aeneas.Std.WP.spec_bind calls
  rintro ⟨evaluated, emitted, status⟩ ⟨contents, fault, clean⟩
  let rounds1 := core.num.Usize.saturating_add rounds 1#usize
  have stepBound : rounds1.val ≤ rounds.val + 1 := by
    change (min (UScalar.max .Usize) (rounds.val + 1)) % (2 ^ UScalarTy.Usize.numBits) ≤ _
    exact (Nat.mod_le ..).trans (min_le_right ..)
  cases status with
  | Done =>
    have safe (old : RuleRound.Clean program.val kinds previous) :
        RuleRound.Clean program.val kinds all.rows.val := by
      intro e ne bad
      exact (RuleRound.rejected_is_old_or_delta (fun q h no =>
        (inv.delta_eq q).mpr ⟨h, no⟩) bad).elim (old e ne) (clean rfl e ne)
    have emits (q : Quad) := contents rfl q
    have step_eq (q : Quad) : members known q ∨ members emitted q ↔
        q ∈ all.rows.val ∨ Ready program.val kinds all.rows.val q := by
      rw [inv.agrees, emits]
      constructor
      · rintro (old | fresh)
        · exact .inl old
        · exact .inr (RuleRound.delta_is_ready fresh)
      · rintro (old | derivation)
        · exact .inl old
        · rcases RuleRound.ready_is_old_or_delta (fun q mem notOld =>
            (inv.delta_eq q).mpr ⟨mem, notOld⟩) derivation with earlier | fresh
          · exact .inl (inv.processed _ earlier)
          · exact .inr fresh
    have outputInside (q : Quad) (h : members emitted q) : q ∈ domain :=
      heads q (RuleRound.ready_mono inv.bounded (RuleRound.delta_is_ready ((emits q).mp h)))
    have room (it : I) (nd : (pending it).Nodup)
        (eq : ∀ q, q ∈ pending it ↔ members emitted q) : (pending it).length ≤ Usize.max :=
      ((List.subperm_of_subset nd (fun q h => outputInside q ((eq q).mp h))).length_le).trans capacity
    have nextSpec {new : List Quad} (fs : Fresh (members known) (members emitted) new) :
        Fresh (· ∈ all.rows.val) (members emitted) new :=
      ⟨fun q => by rw [fs.mem, inv.agrees], fs.nodup⟩
    have covered {new : List Quad} (fs : Fresh (members known) (members emitted) new) :
        all.rows.val ++ new ⊆ domain := by
      intro q h
      rw [append_fresh (nextSpec fs) q] at h
      exact h.elim (inv.bounded ·) (outputInside q)
    have roomFull (new : List Quad) (fs : Fresh (members known) (members emitted) new) :
        all.rows.val.length + new.length ≤ Usize.max := by
      rw [← List.length_append]
      exact ((List.subperm_of_subset (fresh_facts inv.unique (nextSpec fs)) (covered fs)).length_le).trans capacity
    have roomLog (new : List Quad) (fs : Fresh (members known) (members emitted) new) :
        inferred.val.length + new.length ≤ Usize.max := by
      have le := roomFull new fs
      rw [inv.log_eq, List.length_append] at le
      omega
    apply Aeneas.Std.WP.spec_bind (RuleFrontier.advance_with_correct plan facts single pair known emitted all inferred
      inv.indexed room roomFull roomLog)
    rintro ⟨next, now, full, log⟩ transition
    let new := next.toList.flatMap (fun r => r.rows.val)
    have fs : Fresh (members known) (members emitted) new := transition.novel
    have extension : full.rows.val = all.rows.val ++ new := transition.all_eq
    have updated (q : Quad) : q ∈ full.rows.val ↔ q ∈ all.rows.val ∨ Ready program.val kinds all.rows.val q := by
      rw [extension, append_fresh (nextSpec fs), ← step_eq q, inv.agrees]
    have logs : full.rows.val = seed ++ log.val := by
      rw [extension, inv.log_eq, transition.log_eq, List.append_assoc]
    have nextInv (front : relation.IndexedRelation S P) (existsFront : next = some front) :
        Invariant plan members one two domain seed all.rows.val program.val kinds now full log next := by
      refine ⟨?_, transition.indexed, ?_, ?_, ?_, ?_, logs, ?_, ?_⟩
      · intro q
        rw [transition.known_eq, step_eq, updated]
      · rw [existsFront]
        exact transition.next_indexed front existsFront
      · intro q
        have same : (live full next).rows.val = new := by simp [live, new, existsFront]
        rw [same, extension, append_fresh (nextSpec fs), (nextSpec fs).mem q]
        tauto
      · rw [extension]
        exact fresh_facts inv.unique (nextSpec fs)
      · rw [extension]
        exact covered fs
      · intro q h
        exact (updated q).mpr (.inr h)
      · intro P closed seeds q h
        rcases (updated q).mp h with kept | derived
        · exact inv.sound P closed seeds q kept
        · exact closed all.rows.val (inv.sound P closed seeds) q derived
    have increases (front : relation.IndexedRelation S P) (h : next = some front) :
        all.rows.val.length < full.rows.val.length := by
      have nonempty := transition.progress front h
      have freshLength : 0 < new.length := by
        simpa [new, h, List.length_pos_iff] using nonempty
      rw [extension, List.length_append]
      omega
    cases next with
    | none =>
      have same : full.rows.val = all.rows.val := by simpa [new] using extension
      change (Result.ok (join.Status.Done, log, rounds1, evaluated)) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      have finalBound : rounds1.val + inferred.val.length ≤ rounds.val + log.val.length + 1 := by
        have sameLog : log.val = inferred.val := by simpa using transition.log_eq
        rw [sameLog]
        omega
      refine ⟨⟨?_, fun no => (no rfl).elim⟩, fun old _ => ?_, finalBound⟩
      case refine_2 =>
        rw [← logs, same]
        exact ⟨safe old, inv.unique⟩
      intro _
      rw [← logs]
      refine ⟨?_, ?_, ?_⟩
      · rw [logs]
        exact List.subset_append_left seed log.val
      · intro body here q derived
        have ready := RuleRound.ready_mono (fun _ h => same ▸ here _ h) derived
        exact (updated q).mpr (.inr ready)
      · intro set closed seeds q h
        exact inv.sound set closed seeds q (same ▸ h)
    | some front =>
      change (saturation.close_loop api m n program kinds now full plan log (some front) rounds1 evaluated) ⦃ _ ⦄
      apply Aeneas.Std.WP.spec_mono (close_loop_checked plan facts single pair program kinds valid domain seed all.rows.val capacity heads
        now full log (some front) rounds1 evaluated (nextInv front rfl))
      intro result h
      refine ⟨h.1, fun old => h.2.1 (safe old), ?_⟩
      have grew := increases front rfl
      rw [logs, inv.log_eq, List.length_append, List.length_append] at grew
      have recBound := h.2.2
      omega
  | UnboundFilter | UnboundHead | DefaultInTerm | InvalidKind =>
    exact (Aeneas.Std.WP.spec_ok _).mpr ⟨⟨(fun eq => by cases eq), fun no =>
      ⟨all.rows.val, inv.bounded, inv.sound, RuleRound.delta_failure_is_reachable (fault no)⟩⟩,
      (fun _ eq => by cases eq), (show rounds1.val + inferred.val.length ≤
        rounds.val + inferred.val.length + 1 by omega)⟩
termination_by domain.length - all.rows.val.length
decreasing_by
  have strict := increases front rfl
  have bound : full.rows.val.length ≤ domain.length :=
    (List.subperm_of_subset (nextInv front rfl).unique (nextInv front rfl).bounded).length_le
  change domain.length - full.rows.val.length < domain.length - all.rows.val.length
  omega

theorem close_loop_correct (plan : index_plan.Plan) (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (program : Slice Program) (kinds : Slice U8) (valid : ∀ r ∈ program.val, ValidRule r)
    (domain seed previous : List Quad) (capacity : domain.length ≤ Usize.max)
    (heads : ∀ q, Ready program.val kinds domain q → q ∈ domain)
    (known : F) (all : relation.IndexedRelation S P) (inferred : Rows)
    (delta : Option (relation.IndexedRelation S P)) (rounds evaluations : Usize)
    (inv : Invariant plan members one two domain seed previous program.val kinds known all inferred delta) :
    saturation.close_loop api m n program kinds known all plan inferred delta rounds evaluations ⦃ r =>
      Completion program.val kinds seed domain r.1 r.2.1.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono (close_loop_checked plan facts single pair program kinds valid domain seed
    previous capacity heads known all inferred delta rounds evaluations inv)
  exact fun _ h => h.1

private theorem close_correct (plan : index_plan.Plan) (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (program : Slice Program) (kinds : Slice U8) (valid : ∀ r ∈ program.val, ValidRule r)
    (domain : List Quad) (capacity : domain.length ≤ Usize.max)
    (heads : ∀ q, Ready program.val kinds domain q → q ∈ domain)
    (known : F) (all : relation.IndexedRelation S P)
    (indexed : RuleRelation.Indexed one two plan all) (nd : all.rows.val.Nodup)
    (agrees : ∀ q, members known q ↔ q ∈ all.rows.val) (bounded : all.rows.val ⊆ domain) :
    saturation.close api m n program kinds known all plan ⦃ r =>
      Completion program.val kinds all.rows.val domain r.status r.inferred.val ∧
      (r.status = .Done → RuleRound.Clean program.val kinds (all.rows.val ++ r.inferred.val) ∧
        (all.rows.val ++ r.inferred.val).Nodup) ∧
      r.rounds.val ≤ Cost.roundsLimit (!program.val.isEmpty) r.inferred.val.length ⦄ := by
  unfold saturation.close
  apply Aeneas.Std.WP.spec_bind (core.slice.Slice.is_empty_spec program)
  intro empty isEmpty
  cases empty with
  | true =>
    have noRules : program.val = [] := List.length_eq_zero_iff.mp (by simpa [Slice.length] using isEmpty)
    simp only [ite_true, Aeneas.Std.WP.spec_ok]
    have emptyLog : (alloc.vec.Vec.new Quad).val = [] := rfl
    refine ⟨⟨?_, fun no => (no rfl).elim⟩, fun _ => ?_, ?_⟩
    case refine_3 => simp [Cost.roundsLimit, noRules]
    case refine_2 => simp [RuleRound.Clean, RuleRound.Rejected, noRules, emptyLog, nd]
    intro _
    simp only [emptyLog, List.append_nil, noRules]
    refine ⟨fun _ h => h, ?_, fun _ _ seeds _ h => seeds _ h⟩
    rintro body _ q ⟨rule, noRule, _⟩
    exact (List.not_mem_nil noRule).elim
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have initial : Invariant plan members one two domain all.rows.val [] program.val kinds known all
        (alloc.vec.Vec.new Quad) none :=
      ⟨agrees, indexed, indexed, fun q => by simp [live], nd, bounded,
        by change all.rows.val = all.rows.val ++ []; simp,
        fun q h => (RuleRound.empty_seed_cannot_fire valid q h).elim,
        fun _ _ seeds q belongs => seeds q belongs⟩
    apply Aeneas.Std.WP.spec_bind
      (close_loop_checked plan facts single pair program kinds valid domain all.rows.val [] capacity heads
        known all (alloc.vec.Vec.new Quad) none 0#usize 0#usize initial)
    rintro ⟨status, inferred, rounds, evaluations⟩ result
    change (Result.ok (⟨status, inferred, rounds, evaluations⟩ : saturation.Completed)) ⦃ _ ⦄
    rw [Aeneas.Std.WP.spec_ok]
    refine ⟨result.1, result.2.1 (RuleRound.empty_clean valid), ?_⟩
    have nonempty : program.val ≠ [] := by
      intro eq
      simp [Slice.length, eq] at isEmpty
    have bound : rounds.val + 0 ≤ 0 + inferred.val.length + 1 := result.2.2
    simpa [Cost.roundsLimit, nonempty] using bound

private theorem least_ext {p : List Program} {kinds : Slice U8} {seed seed' result result' : List Quad}
    (sameSeed : ∀ q, q ∈ seed ↔ q ∈ seed') (sameResult : ∀ q, q ∈ result ↔ q ∈ result')
    (proved : Least p kinds seed result) : Least p kinds seed' result' := by
  refine ⟨fun q h => (sameResult q).mp (proved.seeds ((sameSeed q).mpr h)), ?_, ?_⟩
  · intro body fits q derived
    exact (sameResult q).mp (proved.closed body (fun x h => (sameResult x).mpr (fits x h)) q derived)
  · intro set closed seeds q h
    exact proved.minimum set closed (fun x h => seeds x ((sameSeed x).mp h)) q ((sameResult q).mpr h)

/-- Bound the Rust round counter, including the final empty round or an
error. Every *continuing* round extends the log by at least one fact. -/
theorem run_cost (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (program : Slice Program) (kinds : Slice U8) (valid : ∀ r ∈ program.val, ValidRule r)
    (initial : Slice Quad) (domain : List Quad) (capacity : domain.length ≤ Usize.max)
    (seedInside : initial.val ⊆ domain)
    (heads : ∀ q, Ready program.val kinds domain q → q ∈ domain) :
    saturation.run api m n program kinds initial ⦃ r =>
      r.1.rounds.val ≤ Cost.roundsLimit (!program.val.isEmpty) r.1.inferred.val.length ⦄ := by
  unfold saturation.run
  apply Aeneas.Std.WP.spec_bind (RuleIndex.plan_exact program)
  intro plan _
  apply Aeneas.Std.WP.spec_bind (RuleFrontier.seed_with_correct plan facts single pair initial)
  rintro ⟨known, all⟩ seeded
  have bounded : all.rows.val ⊆ domain := fun q belongs => seedInside ((seeded.exact_set q).mp belongs)
  simp only [relation.IndexedRelation.len, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (close_correct plan facts single pair program kinds valid domain capacity heads
    known all seeded.indexed seeded.distinct seeded.agrees bounded)
  rintro result ⟨_, _, bound⟩
  exact (Aeneas.Std.WP.spec_ok _).mpr bound

/-- End-to-end for the rule engine over the encoded input quads. Compilation
must supply valid rules; external collection laws and a finite closed
universe that fits the machine are the remaining premises. -/
theorem run_checked (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (program : Slice Program) (kinds : Slice U8) (valid : ∀ r ∈ program.val, ValidRule r)
    (initial : Slice Quad) (domain : List Quad) (capacity : domain.length ≤ Usize.max)
    (seedInside : initial.val ⊆ domain)
    (heads : ∀ q, Ready program.val kinds domain q → q ∈ domain) :
    saturation.run api m n program kinds initial ⦃ r =>
      Completion program.val kinds initial.val domain r.1.status r.1.inferred.val ∧
      (r.1.status = .Done → RuleRound.Clean program.val kinds (initial.val ++ r.1.inferred.val) ∧
        r.1.inferred.val.Nodup ∧ ∀ row ∈ r.1.inferred.val, row ∉ initial.val) ⦄ := by
  unfold saturation.run
  apply Aeneas.Std.WP.spec_bind (RuleIndex.plan_exact program)
  intro plan _
  apply Aeneas.Std.WP.spec_bind (RuleFrontier.seed_with_correct plan facts single pair initial)
  rintro ⟨known, all⟩ seeded
  have bounded : all.rows.val ⊆ domain := fun q belongs => seedInside ((seeded.exact_set q).mp belongs)
  simp only [relation.IndexedRelation.len, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (close_correct plan facts single pair program kinds valid domain capacity heads
    known all seeded.indexed seeded.distinct seeded.agrees bounded)
  rintro result ⟨proved, safety, _⟩
  rw [Aeneas.Std.WP.spec_ok]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ok
    exact least_ext seeded.exact_set (by intro q; simp only [List.mem_append, seeded.exact_set]) (proved.least ok)
  · intro no
    obtain ⟨seen, fits, reached, e⟩ := proved.error no
    exact ⟨seen, fits, fun set closed seeds q has =>
      reached set closed (fun x hx => seeds x ((seeded.exact_set x).mp hx)) q has, e⟩

  · intro success
    obtain ⟨clean, unique⟩ := safety success
    obtain ⟨_, distinct, disjoint⟩ := List.nodup_append.mp unique
    refine ⟨RuleRound.clean_mono ?_ clean, distinct, ?_⟩
    · intro row mem
      simpa only [List.mem_append, seeded.exact_set] using mem
    · intro row mem old
      exact disjoint row ((seeded.exact_set row).mpr old) row mem rfl

theorem run_correct (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (program : Slice Program) (kinds : Slice U8) (valid : ∀ r ∈ program.val, ValidRule r)
    (initial : Slice Quad) (domain : List Quad) (capacity : domain.length ≤ Usize.max)
    (seedInside : initial.val ⊆ domain)
    (heads : ∀ q, Ready program.val kinds domain q → q ∈ domain) :
    saturation.run api m n program kinds initial ⦃ r =>
      Completion program.val kinds initial.val domain r.1.status r.1.inferred.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono
    (run_checked facts single pair program kinds valid initial domain capacity seedInside heads)
  exact fun _ h => h.1

/-- When the domain excludes erroneous groundings, the Rust computation
returns success with the least closure, not merely a conditional result. -/
theorem run_returns_least (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (program : Slice Program) (kinds : Slice U8) (valid : ∀ r ∈ program.val, ValidRule r)
    (initial : Slice Quad) (domain : List Quad) (capacity : domain.length ≤ Usize.max)
    (seedInside : initial.val ⊆ domain)
    (heads : ∀ q, Ready program.val kinds domain q → q ∈ domain)
    (legal : ∀ e, e ≠ .Done → ¬ Rejected program.val kinds domain e) :
    saturation.run api m n program kinds initial ⦃ r =>
      r.1.status = .Done ∧ Least program.val kinds initial.val (initial.val ++ r.1.inferred.val) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (run_correct facts single pair program kinds valid initial domain capacity seedInside heads)
  intro r certified
  have done : r.1.status = .Done := Classical.byContradiction fun no => by
    obtain ⟨_, bounded, _, bad⟩ := certified.error no
    exact legal _ no (RuleRound.rejection_mono bounded bad)
  exact ⟨done, certified.least done⟩

/-- info: 'RuleSaturation.run_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_correct

/-- info: 'RuleSaturation.run_returns_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_returns_least

/-- A list-backed set with a duplicate-free drain realizes the frontier
laws, independently of the production hash table and its iteration order. -/
theorem facts_witness :
    ∃ a : frontier.FactSet (List Quad) (List Quad),
      FactsContract a (fun xs q => q ∈ xs) id := by
  classical
  let a : frontier.FactSet (List Quad) (List Quad) := {
    joinOutputInst := ⟨fun xs q => .ok (q :: xs)⟩
    empty := .ok []
    with_capacity := fun _ => .ok []
    insert := fun xs q => .ok (decide (q ∉ xs), q :: xs)
    contains := fun xs q => .ok (decide (q ∈ xs))
    drain := fun xs => .ok xs.dedup
    next := fun xs => .ok (xs.head?, xs.tail)
    sort := fun xs => .ok xs }
  refine ⟨a, ⟨?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro xs q
    simp [a, or_comm]
  · simp [a]
  · intro n
    simp [a]
  · intro xs q
    simp [a, or_comm]
  · intro xs q
    simp [a]
  · intro xs
    simp [a, List.nodup_dedup]
  · intro xs
    cases xs <;> simp [a]
  · intro xs
    simp [a]

/-- Slices indexed by keys realize the bucket laws for both key types.
The store law requires append only while there is room. -/
theorem store_witness (K : Type) [DecidableEq K] :
    ∃ b : relation.BucketStore (K → Slice Usize) K,
      StoreContract b (fun buckets k => (buckets k).val.map UScalar.val) := by
  let b : relation.BucketStore (K → Slice Usize) K := {
    empty := .ok (fun _ => Slice.from [] (by simp))
    append := fun t k i =>
      if h : (t k).val.length < Usize.max then
        .ok (fun j => if k = j then
          Slice.from ((t k).val ++ [i]) (by simp; omega) else t j)
      else .ok t
    lookup := fun t k => .ok (t k) }
  refine ⟨b, ?_, ?_, ?_⟩
  · simp [b]
  · intro t k i room
    simp only [List.length_map] at room
    simp only [b, dite_eq_left room, Aeneas.Std.WP.spec_ok]
    intro j
    by_cases h : k = j
    · subst j
      simp
    · simp [h]
  · intro t k
    simp [b]

/-- Any two least results have the same members, independent of scheduling. -/
theorem least_unique {p : List Program} {k : Slice U8} {seed left right : List Quad}
    (a : Least p k seed left) (b : Least p k seed right) (q : Quad) :
    q ∈ left ↔ q ∈ right :=
  ⟨a.minimum _ b.closed (fun _ h => b.seeds h) q,
   b.minimum _ a.closed (fun _ h => a.seeds h) q⟩

/-- Growing the seed preserves previously reachable facts when both runs
complete under the same rules and term interpretation. -/
theorem least_mono {p : List Program} {k : Slice U8} {seed extra left right : List Quad}
    (small : Least p k seed left) (large : Least p k extra right)
    (inc : seed ⊆ extra) : left ⊆ right :=
  fun _ mem => small.minimum _ large.closed (fun _ h => large.seeds (inc h)) _ mem

end RuleSaturation
