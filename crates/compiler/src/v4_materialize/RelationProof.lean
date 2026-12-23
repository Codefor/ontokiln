import crates.compiler.src.v4_materialize.IndexProof
import crates.compiler.src.v4_materialize.BucketKeyProof
import crates.compiler.src.v4_materialize.CandidatesProof
import crates.compiler.src.v4_materialize.BindingProof
import crates.compiler.src.v4_materialize.relation

/-! Refinement of the production relation under an explicit dictionary
contract. Rust HashMap allocation, hashing and collision handling are not
analyzed by these theorems. No opaque HashMap axiom is used. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open MaterializationBucket (field)
namespace RuleRelation

abbrev Quad := MaterializationBucket.Quad
abbrev Key := bucket_key.Key
abbrev Pair := U32 × U32

structure StoreContract {State Key : Type} [DecidableEq Key]
    (api : relation.BucketStore State Key) (contents : State → Key → List Nat) : Prop where
  empty_ok : api.empty ⦃ state => ∀ k, contents state k = [] ⦄
  append_ok (state : State) (key : Key) (row : Usize)
    (room : (contents state key).length < Usize.max) :
    api.append state key row ⦃ out => ∀ k,
      contents out k = contents state k ++ (if key = k then [row.val] else []) ⦄
  lookup_ok (state : State) (key : Key) :
    api.lookup state key ⦃ ids => ids.val.map UScalar.val = contents state key ⦄

def p (q : Quad) := field q 2
def s (q : Quad) := field q 1
def sp (q : Quad) : Pair := (field q 1, field q 2)
def po (q : Quad) : Pair := (field q 2, field q 3)

def expectedFor (rows : List Quad) : Key → Option (List Nat)
  | .All => none
  | .Predicate k => some (expected p k rows)
  | .Subject k => some (expected s k rows)
  | .SubjectPredicate a b => some (expected sp (a, b) rows)
  | .PredicateObject a b => some (expected po (a, b) rows)

def HasKey (q : Quad) : Key → Prop
  | .All => True
  | .Predicate k => p q = k
  | .Subject k => s q = k
  | .SubjectPredicate a b => sp q = (a, b)
  | .PredicateObject a b => po q = (a, b)

def WellIndexed {S P : Type} (single : S → U32 → List Nat) (pair : P → Pair → List Nat)
    (r : relation.IndexedRelation S P) : Prop :=
  (∀ k, single r.by_p k = expected p k r.rows.val) ∧
  (∀ k, single r.by_s k = expected s k r.rows.val) ∧
  (∀ k, pair r.by_sp k = expected sp k r.rows.val) ∧
  (∀ k, pair r.by_po k = expected po k r.rows.val)

def Selection {S P : Type} (r : relation.IndexedRelation S P) (key : Key)
    (c : candidates.Candidates) : Prop :=
  c.rows.val = r.rows.val ∧ c.cursor.val = 0 ∧
  c.index.map (fun ids => ids.val.map UScalar.val) = expectedFor r.rows.val key

variable {S P : Type} {m : relation.BucketStore S U32} {n : relation.BucketStore P Pair}
variable {single : S → U32 → List Nat} {pair : P → Pair → List Nat}

theorem new_correct (ms : StoreContract m single) (ns : StoreContract n pair) :
    relation.IndexedRelation.new m n ⦃ r => r.rows.val = [] ∧ WellIndexed single pair r ⦄ := by
  simp only [relation.IndexedRelation.new, index_plan.Plan.full, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind ms.empty_ok
  intro sm sempty
  apply Aeneas.Std.WP.spec_bind ns.empty_ok
  intro pm pempty
  simp [WellIndexed, expected, sempty, pempty]

private theorem index_room {K : Type} [DecidableEq K] (project : Quad → K) (key : K)
    (rows : List Quad) (room : rows.length < Usize.max) :
    (expected project key rows).length < Usize.max := by
  apply Nat.lt_of_le_of_lt _ room
  simpa [expected] using (List.length_filterMap_le (l := rows.zipIdx)
    (fun (q, i) => if project q = key then some i else none))

/-- Only buckets requested by the writer or advertised to readers need
exact positions. The original four-map obligation remains the dense case. -/
def Indexed (single : S → U32 → List Nat) (pair : P → Pair → List Nat)
    (plan : index_plan.Plan) (r : relation.IndexedRelation S P) : Prop :=
  (∀ k, single r.by_p k = expected p k r.rows.val) ∧
  (plan.subject = true ∨ r.available.subject = true → ∀ k, single r.by_s k = expected s k r.rows.val) ∧
  (plan.sp = true ∨ r.available.sp = true → ∀ k, pair r.by_sp k = expected sp k r.rows.val) ∧
  (plan.po = true ∨ r.available.po = true → ∀ k, pair r.by_po k = expected po k r.rows.val)

abbrev Readable (single : S → U32 → List Nat) (pair : P → Pair → List Nat) :=
  Indexed single pair ⟨false,false,false⟩

theorem WellIndexed.for_plan {r : relation.IndexedRelation S P}
    (h : WellIndexed single pair r) (plan : index_plan.Plan) : Indexed single pair plan r :=
  ⟨h.1, fun _ => h.2.1, fun _ => h.2.2.1, fun _ => h.2.2.2⟩

theorem Indexed.dense {r : relation.IndexedRelation S P}
    (h : Indexed single pair ⟨true,true,true⟩ r) : WellIndexed single pair r :=
  ⟨h.1, h.2.1 (.inl rfl), h.2.2.1 (.inl rfl), h.2.2.2 (.inl rfl)⟩

theorem Indexed.readable {r : relation.IndexedRelation S P} {plan : index_plan.Plan}
    (h : Indexed single pair plan r) : Readable single pair r :=
  ⟨h.1, fun e => h.2.1 (e.imp_left (fun f => (Bool.false_ne_true f).elim)),
    fun e => h.2.2.1 (e.imp_left (fun f => (Bool.false_ne_true f).elim)),
    fun e => h.2.2.2 (e.imp_left (fun f => (Bool.false_ne_true f).elim))⟩

private theorem append_if {K M : Type} [DecidableEq K] {api : relation.BucketStore M K}
    {contents : M → K → List Nat} (laws : StoreContract api contents)
    (state : M) (project : Quad → K) (rows : alloc.vec.Vec Quad) (q : Quad) (key : K)
    (enabled : Bool) (eq : key = project q)
    (valid : enabled = true → ∀ k, contents state k = expected project k rows.val)
    (room : rows.val.length < Usize.max) :
    (if enabled then api.append state key (alloc.vec.Vec.len rows) else Result.ok state) ⦃ after =>
      (enabled = true → ∀ k, contents after k = expected project k (rows.val ++ [q])) ∧
      (enabled = false → after = state) ⦄ := by
  cases enabled with
  | false => simp
  | true =>
    apply Aeneas.Std.WP.spec_mono (laws.append_ok state key (alloc.vec.Vec.len rows)
      (by rw [valid rfl]; exact index_room project _ _ room))
    intro after added
    refine ⟨?_, by simp⟩
    intro _ k
    rw [added, valid rfl, append_row, eq]
    rfl

/-- In addition to logical index completeness, a disabled map stays
physically unchanged and every continuously maintained key remains usable. -/
theorem insert_with_correct (ms : StoreContract m single) (ns : StoreContract n pair)
    (r : relation.IndexedRelation S P) (q : Quad) (plan : index_plan.Plan)
    (valid : Indexed single pair plan r) (room : r.rows.val.length < Usize.max) :
    relation.IndexedRelation.insert_with m n r q plan ⦃ after =>
      after.rows.val = r.rows.val ++ [q] ∧ Indexed single pair plan after ∧
      (∀ k, RuleIndex.has after.available k = (RuleIndex.has r.available k && RuleIndex.has plan k)) ∧
      (plan.subject = false → after.by_s = r.by_s) ∧
      (plan.sp = false → after.by_sp = r.by_sp) ∧
      (plan.po = false → after.by_po = r.by_po) ⦄ := by
  unfold relation.IndexedRelation.insert_with
  dsimp only
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec r.rows q room)
  intro rows appended
  apply Aeneas.Std.WP.spec_bind (MaterializationBucket.for_row_correct q)
  rintro keys ⟨pred, subj, subjPred, predObj⟩
  apply Aeneas.Std.WP.spec_bind (ms.append_ok r.by_p keys.predicate (alloc.vec.Vec.len r.rows)
    (by rw [valid.1, pred]; exact index_room p _ _ room))
  intro byp hp
  simp only [index_plan.Plan.retain, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (append_if ms r.by_s s r.rows q keys.subject plan.subject
    subj (fun e => valid.2.1 (.inl e)) room)
  intro bys hs
  apply Aeneas.Std.WP.spec_bind (append_if ns r.by_sp sp r.rows q keys.subject_predicate plan.sp
    subjPred (fun e => valid.2.2.1 (.inl e)) room)
  intro bysp hsp
  have hp' (k) : single byp k = expected p k rows.val := by
    rw [hp, valid.1, appended, append_row, pred]
    rfl
  have kept {a b : Bool} (e : b = true ∨ (a && b) = true) : b = true :=
    e.elim id (fun h => (Bool.and_eq_true _ _ |>.mp h).2)
  split
  · rename_i enabled
    apply Aeneas.Std.WP.spec_bind (ns.append_ok r.by_po keys.predicate_object (alloc.vec.Vec.len r.rows)
      (by rw [valid.2.2.2 (.inl enabled), predObj]; exact index_room po _ _ room))
    intro bypo hpo
    rw [Aeneas.Std.WP.spec_ok]
    refine ⟨appended, ⟨hp', fun e => appended.symm ▸ hs.1 (kept e),
      fun e => appended.symm ▸ hsp.1 (kept e), fun _ k => ?_⟩,
      by intro k; cases k <;> rfl, hs.2, hsp.2, by simp [enabled]⟩
    simp only [hpo, valid.2.2.2 (.inl enabled), appended, append_row, predObj]
    rfl
  · rename_i disabled
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨appended, ⟨hp', fun e => appended.symm ▸ hs.1 (kept e),
      fun e => appended.symm ▸ hsp.1 (kept e), fun e => (disabled (kept e)).elim⟩,
      by intro k; cases k <;> rfl, hs.2, hsp.2, fun _ => rfl⟩

theorem insert_correct (ms : StoreContract m single) (ns : StoreContract n pair)
    (r : relation.IndexedRelation S P) (q : Quad) (valid : WellIndexed single pair r)
    (room : r.rows.val.length < Usize.max) :
    relation.IndexedRelation.insert m n r q ⦃ after =>
      after.rows.val = r.rows.val ++ [q] ∧ WellIndexed single pair after ⦄ := by
  simp only [relation.IndexedRelation.insert, index_plan.Plan.full, Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_mono
    (insert_with_correct ms ns r q ⟨true,true,true⟩ (valid.for_plan _) room)
  exact fun _ h => ⟨h.1, h.2.1.dense⟩

def AtKey (single : S → U32 → List Nat) (pair : P → Pair → List Nat)
    (r : relation.IndexedRelation S P) : Key → Prop
  | .All => True
  | .Predicate k => single r.by_p k = expected p k r.rows.val
  | .Subject k => single r.by_s k = expected s k r.rows.val
  | .SubjectPredicate a b => pair r.by_sp (a,b) = expected sp (a,b) r.rows.val
  | .PredicateObject a b => pair r.by_po (a,b) = expected po (a,b) r.rows.val

private theorem select_at (ms : StoreContract m single) (ns : StoreContract n pair)
    (r : relation.IndexedRelation S P) (key : Key) (valid : AtKey single pair r key) :
    relation.IndexedRelation.select m n r key ⦃ c => Selection r key c ⦄ := by
  unfold relation.IndexedRelation.select
  cases key with
  | All => simp [Selection, expectedFor, candidates.Candidates.new, alloc.vec.Vec.deref]
  | Predicate k =>
    simp only [Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (ms.lookup_ok r.by_p k)
    intro ids read
    simp only [AtKey] at valid
    simp [Selection, expectedFor, candidates.Candidates.new, alloc.vec.Vec.deref, read, valid]
  | Subject k =>
    simp only [Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (ms.lookup_ok r.by_s k)
    intro ids read
    simp only [AtKey] at valid
    simp [Selection, expectedFor, candidates.Candidates.new, alloc.vec.Vec.deref, read, valid]
  | SubjectPredicate a b =>
    simp only [Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (ns.lookup_ok r.by_sp (a, b))
    intro ids read
    simp only [AtKey] at valid
    simp [Selection, expectedFor, candidates.Candidates.new, alloc.vec.Vec.deref, read, valid]
  | PredicateObject a b =>
    simp only [Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (ns.lookup_ok r.by_po (a, b))
    intro ids read
    simp only [AtKey] at valid
    simp [Selection, expectedFor, candidates.Candidates.new, alloc.vec.Vec.deref, read, valid]

theorem select_correct (ms : StoreContract m single) (ns : StoreContract n pair)
    (r : relation.IndexedRelation S P) (key : Key) (valid : WellIndexed single pair r) :
    relation.IndexedRelation.select m n r key ⦃ c => Selection r key c ⦄ := by
  apply select_at ms ns r key
  cases key <;> simp [AtKey, valid.1, valid.2.1, valid.2.2.1, valid.2.2.2]

private theorem available_correct (r : relation.IndexedRelation S P) (valid : Readable single pair r)
    (key : Key) :
    r.available.available key ⦃ k => AtKey single pair r k ∧ (k = key ∨ k = .All) ⦄ := by
  cases key with
  | All => exact (Aeneas.Std.WP.spec_ok _).mpr ⟨trivial, .inl rfl⟩
  | Predicate k => exact (Aeneas.Std.WP.spec_ok _).mpr ⟨valid.1 k, .inl rfl⟩
  | Subject k =>
    simp only [index_plan.Plan.available]
    split
    · exact (Aeneas.Std.WP.spec_ok _).mpr ⟨valid.2.1 (.inr ‹_›) k, .inl rfl⟩
    · simp [AtKey]
  | SubjectPredicate a b =>
    simp only [index_plan.Plan.available]
    split
    · exact (Aeneas.Std.WP.spec_ok _).mpr ⟨valid.2.2.1 (.inr ‹_›) (a,b), .inl rfl⟩
    · simp [AtKey]
  | PredicateObject a b =>
    simp only [index_plan.Plan.available]
    split
    · exact (Aeneas.Std.WP.spec_ok _).mpr ⟨valid.2.2.2 (.inr ‹_›) (a,b), .inl rfl⟩
    · simp [AtKey]

private theorem index_mem_spec (rows : List Quad) (key : Key)
    (idx : Slice Usize) (repr : expectedFor rows key = some (idx.val.map UScalar.val)) (i : Nat) :
    i ∈ idx.val.map UScalar.val ↔ ∃ q, rows[i]? = some q ∧ HasKey q key := by
  cases key
  · simp [expectedFor] at repr
  all_goals
    simp only [expectedFor, Option.some.injEq] at repr
    rw [← repr]
    exact expected_mem _ _ _ _

theorem selection_in_bounds {r : relation.IndexedRelation S P} {key : Key}
    {c : candidates.Candidates} (spec : Selection r key c) :
    RuleCandidates.Valid c.rows c.index := by
  intro ids hi row present
  rw [spec.1]
  have seen : row.val ∈ ids.val.map UScalar.val := List.mem_map.mpr ⟨row, present, rfl⟩
  have repr := spec.2.2.symm
  rw [hi] at repr
  obtain ⟨q, h, _⟩ := (index_mem_spec r.rows.val key ids repr row.val).mp seen
  exact List.getElem?_eq_some_iff.mp h |>.choose

theorem selection_contains {r : relation.IndexedRelation S P} {key : Key}
    {c : candidates.Candidates} (spec : Selection r key c)
    {q : Quad} (present : q ∈ r.rows.val) (eligible : HasKey q key) :
    q ∈ RuleCandidates.selected c.rows c.index := by
  cases hi : c.index with
  | none => simpa [RuleCandidates.selected, hi, spec.1] using present
  | some ids =>
    obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp present
    have repr := spec.2.2.symm
    rw [hi] at repr
    have seen := (index_mem_spec r.rows.val key ids repr i).mpr ⟨q, pos, eligible⟩
    obtain ⟨row, included, hr⟩ := List.mem_map.mp seen
    simp only [RuleCandidates.selected, List.mem_map]
    exact ⟨row, included, by simp [spec.1, hr, pos]⟩

open RuleBinding.Source (Pattern atBinding)

def Follows (pat : Pattern) (q : Quad) : Prop :=
  MaterializationBucket.Allows (atBinding pat 1) (field q 1) ∧
  MaterializationBucket.Allows (atBinding pat 2) (field q 2) ∧
  MaterializationBucket.Allows (atBinding pat 3) (field q 3)

private theorem read_pattern (pat : Pattern) (i : Usize) (inside : i.val < 4) :
    Aeneas.Std.Array.index_usize pat i = .ok (atBinding pat i.val) := by
  have hi : i.val < pat.val.length := by simpa using inside
  simp [Aeneas.Std.Array.index_usize, atBinding, List.getElem?_eq_getElem hi]

private theorem keys_cover_key (q : Quad) (key : Key)
    (keys : bucket_key.Keys) (correct : MaterializationBucket.KeysOf q keys) :
    MaterializationBucket.CoveredBy keys key → HasKey q key := by
  obtain ⟨hp, hs, hsp, hpo⟩ := correct
  cases key <;> simp [MaterializationBucket.CoveredBy, HasKey, hp, hs, hsp, hpo, p, s, sp, po]

/-- The actual Rust candidates wrapper obtains valid IDs and never omits a
row satisfying the bound coordinates, given a valid four-map index. -/
theorem candidates_readable (ms : StoreContract m single) (ns : StoreContract n pair)
    (r : relation.IndexedRelation S P) (pat : Pattern) (valid : Readable single pair r) :
    relation.IndexedRelation.candidates m n r pat ⦃ c =>
      c.rows.val = r.rows.val ∧ c.cursor.val = 0 ∧ RuleCandidates.Valid c.rows c.index ∧
      (∀ q ∈ r.rows.val, Follows pat q → q ∈ RuleCandidates.selected c.rows c.index) ⦄ := by
  unfold relation.IndexedRelation.candidates
  simp only [read_pattern _ _ (by decide : (1#usize).val < 4),
    read_pattern _ _ (by decide : (2#usize).val < 4),
    read_pattern _ _ (by decide : (3#usize).val < 4), Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (MaterializationBucket.choose_covers
    (atBinding pat 1) (atBinding pat 2) (atBinding pat 3))
  intro key chosen
  apply Aeneas.Std.WP.spec_bind (available_correct r valid key)
  rintro actual ⟨available, sameKey⟩
  apply Aeneas.Std.WP.spec_mono (select_at ms ns r actual available)
  intro curs spec
  refine ⟨spec.1, spec.2.1, selection_in_bounds spec, ?_⟩
  intro q present follows
  let keys : bucket_key.Keys := ⟨p q, s q, sp q, po q⟩
  have same : MaterializationBucket.KeysOf q keys := ⟨rfl, rfl, rfl, rfl⟩
  rcases sameKey with rfl | rfl
  · exact selection_contains spec present
      (keys_cover_key q actual keys same (chosen.2 q keys same follows.1 follows.2.1 follows.2.2))

  · exact selection_contains spec present trivial

theorem candidates_correct (ms : StoreContract m single) (ns : StoreContract n pair)
    (r : relation.IndexedRelation S P) (pat : Pattern) (valid : WellIndexed single pair r) :
    relation.IndexedRelation.candidates m n r pat ⦃ c =>
      c.rows.val = r.rows.val ∧ c.cursor.val = 0 ∧ RuleCandidates.Valid c.rows c.index ∧
      (∀ q ∈ r.rows.val, Follows pat q → q ∈ RuleCandidates.selected c.rows c.index) ⦄ := by
  exact candidates_readable ms ns r pat (valid.for_plan _)

/-- Logical driver for the same sequence of Rust inserts used to populate
either an all-facts relation or a delta relation. -/
def addRows (m : relation.BucketStore S U32) (n : relation.BucketStore P Pair) :
    List Quad → relation.IndexedRelation S P → Result (relation.IndexedRelation S P)
  | [], rel => .ok rel
  | q :: rest, rel => do
    let after ← relation.IndexedRelation.insert m n rel q
    addRows m n rest after

theorem addRows_correct (ms : StoreContract m single) (ns : StoreContract n pair)
    (rows : List Quad) (rel : relation.IndexedRelation S P)
    (valid : WellIndexed single pair rel)
    (room : rel.rows.val.length + rows.length ≤ Usize.max) :
    addRows m n rows rel ⦃ after =>
      after.rows.val = rel.rows.val ++ rows ∧ WellIndexed single pair after ⦄ := by
  induction rows generalizing rel with
  | nil => simpa [addRows] using valid
  | cons q rest ih =>
    unfold addRows
    have first : rel.rows.val.length < Usize.max := by simp only [List.length_cons] at room; omega
    apply Aeneas.Std.WP.spec_bind (insert_correct ms ns rel q valid first)
    intro after ⟨appended, indices⟩
    have more : after.rows.val.length + rest.length ≤ Usize.max := by
      rw [appended]
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega
    apply Aeneas.Std.WP.spec_mono (ih after indices more)
    intro final ⟨kept, finalIndex⟩
    exact ⟨by simp [kept, appended, List.append_assoc], finalIndex⟩

def build (m : relation.BucketStore S U32) (n : relation.BucketStore P Pair)
    (rows : List Quad) : Result (relation.IndexedRelation S P) := do
  let rel ← relation.IndexedRelation.new m n
  addRows m n rows rel

theorem build_correct (ms : StoreContract m single) (ns : StoreContract n pair)
    (rows : List Quad) (room : rows.length ≤ Usize.max) :
    build m n rows ⦃ rel => rel.rows.val = rows ∧ WellIndexed single pair rel ⦄ := by
  unfold build
  apply Aeneas.Std.WP.spec_bind (new_correct ms ns)
  intro rel ⟨empty, valid⟩
  simpa only [empty, List.nil_append] using
    addRows_correct ms ns rows rel valid (by simpa [empty] using room)

/-- info: 'RuleRelation.build_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms build_correct
/-- info: 'RuleRelation.candidates_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms candidates_correct

/-- info: 'RuleRelation.new_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_correct
/-- info: 'RuleRelation.insert_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insert_correct
/-- info: 'RuleRelation.select_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_correct
/-- info: 'RuleRelation.selection_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selection_contains

end RuleRelation
