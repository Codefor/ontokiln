import src.engine.Cost
import crates.compiler.src.v4_materialize.JoinProof

/-! Verify the actual frontier transition. The collection boundary consists of
membership, insertion, forward iteration over a set, and reordering. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleRelation (Quad Pair StoreContract WellIndexed)
open RuleJoin (OutputContract)

namespace RuleFrontier

abbrev Rows := alloc.vec.Vec Quad

/-- The independent set equation for one round. -/
structure Fresh (known emitted : Quad → Prop) (rows : List Quad) : Prop where
  mem : ∀ q, q ∈ rows ↔ emitted q ∧ ¬ known q
  nodup : rows.Nodup

structure FactsContract {I F : Type} (api : frontier.FactSet F I)
    (members : F → Quad → Prop) (pending : I → List Quad) : Prop where
  output : OutputContract api.joinOutputInst members
  empty : api.empty ⦃ out => ∀ q, ¬ members out q ⦄
  reserve (n : Usize) : api.with_capacity n ⦃ out => ∀ q, ¬ members out q ⦄
  insert (known : F) (q : Quad) : api.insert known q ⦃ r =>
    (r.1 = true ↔ ¬ members known q) ∧ (∀ x, members r.2 x ↔ members known x ∨ x = q) ⦄
  lookup (known : F) (q : Quad) : api.contains known q ⦃ b => b = true ↔ members known q ⦄
  drain (items : F) : api.drain items ⦃ it => (pending it).Nodup ∧
    (∀ q, q ∈ pending it ↔ members items q) ⦄
  next (it : I) : api.next it ⦃ r => match r.1 with
    | none => pending it = []
    | some q => pending it = q :: pending r.2 ⦄
  sort (v : Rows) : api.sort v ⦃ sorted => sorted.val.Perm v.val ⦄

variable {I F S P : Type} {api : frontier.FactSet F I}
  {members : F → Quad → Prop} {pending : I → List Quad}
  {m : relation.BucketStore S U32} {n : relation.BucketStore P Pair}
  {one : S → U32 → List Nat} {two : P → Pair → List Nat}

structure Seeded (members : F → Quad → Prop) (one : S → U32 → List Nat)
    (two : P → Pair → List Nat) (input : List Quad) (known : F)
    (all : relation.IndexedRelation S P) : Prop where
  agrees : ∀ q, members known q ↔ q ∈ all.rows.val
  exact_set : ∀ q, q ∈ all.rows.val ↔ q ∈ input
  indexed : WellIndexed one two all
  distinct : all.rows.val.Nodup

structure PlannedSeed (plan : index_plan.Plan) (members : F → Quad → Prop) (one : S → U32 → List Nat)
    (two : P → Pair → List Nat) (input : List Quad) (known : F)
    (all : relation.IndexedRelation S P) : Prop where
  agrees : ∀ q, members known q ↔ q ∈ all.rows.val
  exact_set : ∀ q, q ∈ all.rows.val ↔ q ∈ input
  indexed : RuleRelation.Indexed one two plan all
  distinct : all.rows.val.Nodup

private theorem insert_seed_correct (plan : index_plan.Plan) (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (known : F) (all : relation.IndexedRelation S P) (q : Quad)
    (valid : RuleRelation.Indexed one two plan all) (distinct : all.rows.val.Nodup)
    (agrees : ∀ x, members known x ↔ x ∈ all.rows.val)
    (room : all.rows.val.length < Usize.max) :
    frontier.insert_seed api m n known all q plan ⦃ r =>
      RuleRelation.Indexed one two plan r.2 ∧ r.2.rows.val.Nodup ∧
        (∀ x, members r.1 x ↔ x ∈ r.2.rows.val) ∧
        (∀ x, x ∈ r.2.rows.val ↔ x ∈ all.rows.val ∨ x = q) ∧
        r.2.rows.val.length ≤ all.rows.val.length + 1 ⦄ := by
  unfold frontier.insert_seed
  refine Aeneas.Std.WP.spec_bind (k := fun (added, now) =>
    if added then do
      let full ← relation.IndexedRelation.insert_with m n all q plan
      Result.ok (now, full)
    else Result.ok (now, all)) (facts.insert known q) ?_
  rintro ⟨added, now⟩ ⟨didAdd, membersNow⟩
  cases added with
  | false =>
    have knownQ : q ∈ all.rows.val := (agrees q).mp (by simpa using didAdd)
    simp only [Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok]
    have kept (x : Quad) : x ∈ all.rows.val ↔ x ∈ all.rows.val ∨ x = q := by
      constructor
      · exact Or.inl
      · rintro (h | rfl)
        · exact h
        · exact knownQ
    exact ⟨valid, distinct, fun x => (membersNow x).trans ((or_congr (agrees x) Iff.rfl).trans (kept x).symm),
      kept, by omega⟩
  | true =>
    simp only [ite_true]
    refine Aeneas.Std.WP.spec_bind (k := fun full => Result.ok (now, full))
      (RuleRelation.insert_with_correct single pair all q plan valid room) ?_
    intro full ⟨appended, good, _⟩
    rw [Aeneas.Std.WP.spec_ok]
    have fresh : q ∉ all.rows.val := (didAdd.mp rfl) ∘ (agrees q).mpr
    have addedMem (x : Quad) : x ∈ full.rows.val ↔ x ∈ all.rows.val ∨ x = q := by
      rw [appended, List.mem_append, List.mem_singleton]
    refine ⟨good, ?_, fun x => (membersNow x).trans
      ((or_congr (agrees x) Iff.rfl).trans (addedMem x).symm), addedMem, by simp [appended]⟩
    rw [appended, List.nodup_append]
    refine ⟨distinct, by simp, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    exact fun x h eq => fresh (eq ▸ h)

private theorem seed_loop_correct (plan : index_plan.Plan) (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (rows : Slice Quad) (known : F) (all : relation.IndexedRelation S P)
    (valid : RuleRelation.Indexed one two plan all) (distinct : all.rows.val.Nodup)
    (agrees : ∀ q, members known q ↔ q ∈ all.rows.val) (i : Usize)
    (room : all.rows.val.length + (rows.val.drop i.val).length ≤ Usize.max) :
    frontier.seed_with_loop api m n rows plan known all i ⦃ r =>
      PlannedSeed plan members one two (all.rows.val ++ rows.val.drop i.val) r.1 r.2 ⦄ := by
  classical
  rw [frontier.seed_with_loop.eq_def]
  dsimp only
  split
  · rename_i more
    have fits : i.val < rows.val.length := by scalar_tac
    have dropAt := List.drop_eq_getElem_cons fits
    rw [dropAt] at room ⊢
    simp only [List.length_cons] at room
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec rows i fits)
    intro q read
    rw [← read]
    apply Aeneas.Std.WP.spec_bind
      (insert_seed_correct plan facts single pair known all q valid distinct agrees (by omega))
    rintro ⟨now, full⟩ ⟨indexed, unique, same, membership, count⟩
    dsimp only at indexed unique same membership count
    step as ⟨j, next⟩
    rw [← next] at room ⊢
    apply Aeneas.Std.WP.spec_mono
      (seed_loop_correct plan facts single pair rows now full indexed unique same j (by omega))
    intro r spec
    refine ⟨spec.agrees, ?_, spec.indexed, spec.distinct⟩
    intro x
    rw [spec.exact_set, List.mem_append, List.mem_append, membership, List.mem_cons, or_assoc]
  · rename_i done
    have finished : rows.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le finished, List.append_nil, Aeneas.Std.WP.spec_ok]
    exact ⟨agrees, fun _ => Iff.rfl, valid, distinct⟩
termination_by rows.val.length - i.val
decreasing_by scalar_decr_tac

theorem seed_with_correct (plan : index_plan.Plan) (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two) (rows : Slice Quad) :
    frontier.seed_with api m n rows plan ⦃ r => PlannedSeed plan members one two rows.val r.1 r.2 ⦄ := by
  unfold frontier.seed_with
  apply Aeneas.Std.WP.spec_bind (facts.reserve (Slice.len rows))
  intro known emptySet
  apply Aeneas.Std.WP.spec_bind (RuleRelation.new_correct single pair)
  intro all ⟨empty, valid⟩
  have zero : (0#usize).val = 0 := by decide
  simpa only [zero, List.drop_zero, empty, List.nil_append] using
    seed_loop_correct plan facts single pair rows known all (valid.for_plan plan) (by simp [empty])
      (by intro q; simp [empty, emptySet q]) 0#usize (by simp [zero, empty])

theorem seed_correct (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two) (rows : Slice Quad) :
    frontier.seed api m n rows ⦃ r => Seeded members one two rows.val r.1 r.2 ⦄ := by

  simp only [frontier.seed, index_plan.Plan.full, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_mono (seed_with_correct ⟨true,true,true⟩ facts single pair rows)
  exact fun _ h => ⟨h.agrees, h.exact_set, h.indexed.dense, h.distinct⟩

noncomputable def unknown (known : Quad → Prop) (rows : List Quad) : List Quad :=
  open Classical in rows.filter (fun q => decide (¬ known q))

private theorem mem_unknown {known : Quad → Prop} {rows : List Quad} {q : Quad} :
    q ∈ unknown known rows ↔ q ∈ rows ∧ ¬ known q := by
  simp [unknown]

private theorem unknown_cons {known : Quad → Prop} {q : Quad} {qs : List Quad} :
    unknown known (q :: qs) = @ite _ (known q) (Classical.propDecidable _)
      (unknown known qs) (q :: unknown known qs) := by
  classical
  by_cases here : known q <;> simp [unknown, here]

private theorem novel_loop_correct (facts : FactsContract api members pending)
    (it : I) (known : F) (acc : Rows)
    (room : acc.val.length + (pending it).length ≤ Usize.max) :
    frontier.novel_loop api it known acc ⦃ new =>
      new.val = acc.val ++ unknown (members known) (pending it) ⦄ := by
  classical
  rw [frontier.novel_loop.eq_def]
  apply Aeneas.Std.WP.spec_bind (facts.next it)
  rintro ⟨item, rest⟩ next
  cases item with
  | none =>
    change pending it = [] at next
    simp [next, unknown]
  | some q =>
    change pending it = q :: pending rest at next
    apply Aeneas.Std.WP.spec_bind (facts.lookup known q)
    intro seen found
    rw [next, unknown_cons]
    have short : acc.val.length + (pending rest).length < Usize.max := by
      simp only [next, List.length_cons] at room
      omega
    cases seen with
    | false =>
      have unseen : ¬ members known q := by simpa using found
      simp only [Bool.false_eq_true, ite_false, ite_eq_right unseen]
      apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec acc q (by omega))
      intro extended appended
      apply Aeneas.Std.WP.spec_mono (novel_loop_correct facts rest known extended (by
        rw [appended]; simp; omega))
      intro out eq
      simpa [appended, List.append_assoc] using eq
    | true =>
      have seen := found.mp rfl
      simp only [ite_true, ite_eq_left seen]
      exact novel_loop_correct facts rest known acc (by omega)
termination_by (pending it).length
decreasing_by
  all_goals rw [next]; simp

private theorem novel_correct (facts : FactsContract api members pending) (known emitted : F)
    (room : ∀ it, (pending it).Nodup → (∀ q, q ∈ pending it ↔ members emitted q) → (pending it).length ≤ Usize.max) :
    frontier.novel api known emitted ⦃ new => Fresh (members known) (members emitted) new.val ⦄ := by
  unfold frontier.novel
  apply Aeneas.Std.WP.spec_bind (facts.drain emitted)
  intro it ⟨nodup, enumerated⟩
  apply Aeneas.Std.WP.spec_bind (novel_loop_correct facts it known _ (by simpa using room it nodup enumerated))
  intro new filtered
  change new.val = unknown (members known) (pending it) at filtered
  apply Aeneas.Std.WP.spec_mono (facts.sort new)
  intro sorted perm
  refine ⟨fun q => ?_, perm.nodup_iff.mpr ?_⟩
  · rw [perm.mem_iff, filtered, mem_unknown, enumerated]
  · rw [filtered]
    exact nodup.filter _

structure Transition (members : F → Quad → Prop)
    (one : S → U32 → List Nat) (two : P → Pair → List Nat)
    (known emitted : F) (all : relation.IndexedRelation S P) (inferred : Rows)
    (next : Option (relation.IndexedRelation S P)) (now : F)
    (full : relation.IndexedRelation S P) (log : Rows) : Prop where
  novel : Fresh (members known) (members emitted) (next.toList.flatMap (fun r => r.rows.val))
  progress : ∀ r, next = some r → r.rows.val ≠ []
  known_eq : ∀ q, members now q ↔ members known q ∨ members emitted q
  all_eq : full.rows.val = all.rows.val ++ next.toList.flatMap (fun r => r.rows.val)
  log_eq : log.val = inferred.val ++ next.toList.flatMap (fun r => r.rows.val)
  indexed : WellIndexed one two full
  next_indexed : ∀ r, next = some r → WellIndexed one two r

structure Installed (plan : index_plan.Plan) (members : F → Quad → Prop)
    (one : S → U32 → List Nat) (two : P → Pair → List Nat)
    (items : List Quad) (known : F) (all upcoming : relation.IndexedRelation S P) (inferred : Rows)
    (front : relation.IndexedRelation S P) (now : F) (full : relation.IndexedRelation S P) (log : Rows) : Prop where
  known_eq : ∀ q, members now q ↔ members known q ∨ q ∈ items
  rows_eq : full.rows.val = all.rows.val ++ items
  next_eq : front.rows.val = upcoming.rows.val ++ items
  inferred_eq : log.val = inferred.val ++ items
  full_valid : RuleRelation.Indexed one two plan full
  next_valid : RuleRelation.Indexed one two plan front

private theorem install_loop_correct (plan : index_plan.Plan) (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (items : Slice Quad) (known : F) (all upcoming : relation.IndexedRelation S P) (inferred : Rows)
    (valid : RuleRelation.Indexed one two plan all) (upValid : RuleRelation.Indexed one two plan upcoming) (i : Usize)
    (roomFull : all.rows.val.length + (items.val.drop i.val).length ≤ Usize.max)
    (roomDelta : upcoming.rows.val.length + (items.val.drop i.val).length ≤ Usize.max)
    (roomLog : inferred.val.length + (items.val.drop i.val).length ≤ Usize.max) :
    frontier.install_loop api m n items plan known all inferred upcoming i ⦃ r =>
      Installed plan members one two (items.val.drop i.val) known all upcoming inferred r.1 r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  rw [frontier.install_loop.eq_def]
  dsimp only
  split
  · rename_i more
    have fits : i.val < items.val.length := by scalar_tac
    have drops := List.drop_eq_getElem_cons fits
    rw [drops]
    rw [drops] at roomFull roomDelta roomLog
    simp only [List.length_cons] at roomFull roomDelta roomLog
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec items i fits)
    intro q hq
    rw [← hq] at *
    apply Aeneas.Std.WP.spec_bind (facts.output.insert known q)
    intro next ins
    apply Aeneas.Std.WP.spec_bind (RuleRelation.insert_with_correct single pair all q plan valid (by omega))
    intro full ⟨rows, indexed, _⟩
    apply Aeneas.Std.WP.spec_bind (RuleRelation.insert_with_correct single pair upcoming q plan upValid (by omega))
    intro front ⟨delta, nextIndex, _⟩
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec inferred q (by omega))
    intro log logs
    step as ⟨j, nextCol⟩
    rw [← nextCol] at roomFull roomDelta roomLog ⊢
    apply Aeneas.Std.WP.spec_mono
      (install_loop_correct plan facts single pair items next full front log indexed nextIndex j
        (by rw [rows]; simp only [List.length_append, List.length_singleton]; omega)
        (by rw [delta]; simp only [List.length_append, List.length_singleton]; omega)
        (by rw [logs]; simp only [List.length_append, List.length_singleton]; omega))
    intro r post
    refine ⟨?_, ?_, ?_, ?_, post.full_valid, post.next_valid⟩
    · intro x
      rw [post.known_eq, ins, List.mem_cons, or_assoc]
    · rw [post.rows_eq, rows]; simp
    · rw [post.next_eq, delta]; simp
    · rw [post.inferred_eq, logs]; simp
  · rename_i endOf
    have allDone : items.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le allDone, Aeneas.Std.WP.spec_ok]
    exact ⟨by simp, by simp, by simp, by simp, valid, upValid⟩
termination_by items.val.length - i.val
decreasing_by scalar_decr_tac

private theorem install_correct (plan : index_plan.Plan) (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (items : Slice Quad) (known : F) (all : relation.IndexedRelation S P) (inferred : Rows)
    (valid : RuleRelation.Indexed one two plan all)
    (roomFull : all.rows.val.length + items.val.length ≤ Usize.max)
    (roomLog : inferred.val.length + items.val.length ≤ Usize.max) :
    frontier.install api m n items plan known all inferred ⦃ r =>
      (∀ q, members r.2.1 q ↔ members known q ∨ q ∈ items.val) ∧
      r.2.2.1.rows.val = all.rows.val ++ items.val ∧ r.1.rows.val = items.val ∧
      r.2.2.2.val = inferred.val ++ items.val ∧
      RuleRelation.Indexed one two plan r.2.2.1 ∧ RuleRelation.Indexed one two plan r.1 ⦄ := by
  unfold frontier.install
  apply Aeneas.Std.WP.spec_bind (RuleRelation.new_correct single pair)
  intro upcoming ⟨empty, upValid⟩
  have zero : (0#usize).val = 0 := by decide
  apply Aeneas.Std.WP.spec_mono
    (install_loop_correct plan facts single pair items known all upcoming inferred valid (upValid.for_plan plan) 0#usize
      (by simpa [zero] using roomFull) (by simp [zero, empty])
      (by simpa [zero] using roomLog))
  intro r post
  have h := post.known_eq
  exact ⟨by simpa [zero] using h, by simpa [zero] using post.rows_eq,
    by have eq := post.next_eq; simpa only [zero, empty, List.drop_zero, List.nil_append] using eq, by simpa [zero] using post.inferred_eq,
    post.full_valid, post.next_valid⟩

structure PlannedTransition (plan : index_plan.Plan) (members : F → Quad → Prop)
    (one : S → U32 → List Nat) (two : P → Pair → List Nat)
    (known emitted : F) (all : relation.IndexedRelation S P) (inferred : Rows)
    (next : Option (relation.IndexedRelation S P)) (now : F)
    (full : relation.IndexedRelation S P) (log : Rows) : Prop where
  novel : Fresh (members known) (members emitted) (next.toList.flatMap (fun r => r.rows.val))
  progress : ∀ r, next = some r → r.rows.val ≠ []
  known_eq : ∀ q, members now q ↔ members known q ∨ members emitted q
  all_eq : full.rows.val = all.rows.val ++ next.toList.flatMap (fun r => r.rows.val)
  log_eq : log.val = inferred.val ++ next.toList.flatMap (fun r => r.rows.val)
  indexed : RuleRelation.Indexed one two plan full
  next_indexed : ∀ r, next = some r → RuleRelation.Indexed one two plan r

theorem advance_with_correct (plan : index_plan.Plan) (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (known emitted : F) (all : relation.IndexedRelation S P) (inferred : Rows)
    (valid : RuleRelation.Indexed one two plan all)
    (room : ∀ it, (pending it).Nodup → (∀ q, q ∈ pending it ↔ members emitted q) → (pending it).length ≤ Usize.max)
    (roomFull : ∀ rows, Fresh (members known) (members emitted) rows →
      all.rows.val.length + rows.length ≤ Usize.max)
    (roomLog : ∀ rows, Fresh (members known) (members emitted) rows →
      inferred.val.length + rows.length ≤ Usize.max) :
    frontier.advance_with api m n known all inferred emitted plan ⦃ r =>
      PlannedTransition plan members one two known emitted all inferred r.1 r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  classical
  unfold frontier.advance_with
  apply Aeneas.Std.WP.spec_bind (novel_correct facts known emitted room)
  intro new spec
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.is_empty.spec new)
  intro b h
  have union (now : F) (eq : ∀ q, members now q ↔ members known q ∨ q ∈ new.val) (q : Quad) :
      members now q ↔ members known q ∨ members emitted q := by
    rw [eq, spec.mem]; tauto
  cases b with
  | true =>
    have empty : new.val = [] := List.length_eq_zero_iff.mp (by simpa using h)
    simp only [ite_true, Aeneas.Std.WP.spec_ok]
    exact ⟨by simpa [empty] using spec, by simp,
      fun q => union known (by simp [empty]) q, by simp, by simp, valid, by simp⟩
  | false =>
    have nonempty : new.val ≠ [] := by
      intro empty
      simp [alloc.vec.Vec.length, empty] at h
    simp only [Bool.false_eq_true, ite_false]
    have installed := install_correct plan facts single pair (alloc.vec.Vec.deref new)
      known all inferred valid (by simpa [alloc.vec.Vec.deref] using roomFull _ spec)
      (by simpa [alloc.vec.Vec.deref] using roomLog _ spec)
    apply Aeneas.Std.WP.spec_bind installed
    rintro ⟨front, now, full, log⟩ ⟨knownEq, fullEq, deltaEq, logEq, indexed, nextIndex⟩
    change (Result.ok (some front, now, full, log)) ⦃ _ ⦄
    rw [Aeneas.Std.WP.spec_ok]
    simp only [alloc.vec.Vec.deref, Slice.from_val] at knownEq fullEq deltaEq logEq
    exact ⟨by simpa [deltaEq] using spec, by simpa [deltaEq] using nonempty,
      union now knownEq, by simpa [deltaEq] using fullEq, by simpa [deltaEq] using logEq,
      indexed, by simpa using nextIndex⟩

theorem advance_correct (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (known emitted : F) (all : relation.IndexedRelation S P) (inferred : Rows)
    (valid : WellIndexed one two all)
    (room : ∀ it, (pending it).Nodup → (∀ q, q ∈ pending it ↔ members emitted q) → (pending it).length ≤ Usize.max)
    (roomFull : ∀ rows, Fresh (members known) (members emitted) rows →
      all.rows.val.length + rows.length ≤ Usize.max)
    (roomLog : ∀ rows, Fresh (members known) (members emitted) rows →
      inferred.val.length + rows.length ≤ Usize.max) :
    frontier.advance api m n known all inferred emitted ⦃ r =>
      Transition members one two known emitted all inferred r.1 r.2.1 r.2.2.1 r.2.2.2 ⦄ := by

  simp only [frontier.advance, index_plan.Plan.full, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_mono
    (advance_with_correct ⟨true,true,true⟩ facts single pair known emitted all inferred
      (valid.for_plan _) room roomFull roomLog)
  exact fun _ h => ⟨h.novel, h.progress, h.known_eq, h.all_eq, h.log_eq, h.indexed.dense,
    fun r eq => (h.next_indexed r eq).dense⟩

open Classical in
/-- The exact cost of extending both the full relation and the inference log
is the cardinality of the emitted set minus its overlap with known rows.
Any enumeration of the emitted set gives the same count. -/
theorem advance_cost (facts : FactsContract api members pending)
    (single : StoreContract m one) (pair : StoreContract n two)
    (known emitted : F) (all : relation.IndexedRelation S P) (inferred : Rows)
    (valid : WellIndexed one two all)
    (room : ∀ it, (pending it).Nodup → (∀ q, q ∈ pending it ↔ members emitted q) → (pending it).length ≤ Usize.max)
    (roomFull : ∀ rows, Fresh (members known) (members emitted) rows →
      all.rows.val.length + rows.length ≤ Usize.max)
    (roomLog : ∀ rows, Fresh (members known) (members emitted) rows →
      inferred.val.length + rows.length ≤ Usize.max)
    (output : List Quad) (unique : output.Nodup)
    (prior : ∀ q, members known q ↔ q ∈ all.rows.val)
    (outputs : ∀ q, members emitted q ↔ q ∈ output) :
    frontier.advance api m n known all inferred emitted ⦃ r =>
      let count := (Cost.newFacts all.rows.val output).length
      r.2.2.1.rows.val.length = all.rows.val.length + count ∧
      r.2.2.2.val.length = inferred.val.length + count ∧
      (r.1 = none ↔ count = 0) ⦄ := by
  apply Aeneas.Std.WP.spec_mono
    (advance_correct facts single pair known emitted all inferred valid room roomFull roomLog)
  rintro ⟨next, now, full, log⟩ transition
  let delta := next.toList.flatMap (fun r => r.rows.val)
  have same : delta.Perm (Cost.newFacts all.rows.val output) := by
    apply (List.perm_ext_iff_of_nodup transition.novel.nodup (unique.filter _)).mpr
    intro q
    rw [transition.novel.mem, outputs, prior]
    simp
  dsimp only
  rw [transition.all_eq, transition.log_eq, List.length_append, List.length_append, ← same.length_eq]
  refine ⟨rfl, rfl, ?_⟩
  cases next with
  | none => simp [delta]
  | some front => simp [delta, transition.progress front rfl]

/-- info: 'RuleFrontier.seed_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seed_correct

/-- info: 'RuleFrontier.advance_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance_correct

end RuleFrontier
