import crates.compiler.src.v4_materialize.RdfTerminalProof
import crates.compiler.src.v4_materialize.RuleContractProof

/-! Compare the extracted semi-naive solver with the independent meaning
of a named Datalog rule. No closure or error freedom of the input is assumed. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleBinding.Source (Slots envOf coordinates valueOf)
open RDF.Datalog
namespace RdfRefinement

variable {tags : Slice U8} {code : Code} {slot : Index}
  {r : Rule} {p : Program} {rs : List Rule} {seed known : List RDF.Quad}
  {σ : Env} {program : List Program}

theorem admitted (ok : valid rs) (hc : Compiled code rs program) (hp : p ∈ program) :
    RuleContract.WellFormed p := by
  obtain ⟨r, hr, slot, l⟩ := hc.2 p hp
  obtain ⟨nonempty, hs, fs⟩ := safe_rule ok hr
  have bound (x : String) (hx : x ∈ vars r) : RuleContract.Binds p.body.val (slot x) := by
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp ((RDF.mem_distinct _ _).mp hx)
    obtain ⟨v | y, hit, eq⟩ := List.mem_filterMap.mp hx
    · contradiction
    · change some y = some x at eq
      obtain rfl := Option.some.inj eq
      rw [l.body]
      refine ⟨_, List.mem_map_of_mem ha, ?_⟩
      have h := List.mem_map_of_mem (f := cell code slot) hit
      simpa [patternOf, cells, cell] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).1 r hr
    simp only [validRule, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [l.body, List.length_map]
    exact ⟨List.length_pos_iff.mpr nonempty, h.1.1.1.2⟩
  · intro a ha c h
    have fits := (valid_program ok hc hp).2.atoms a ha c h
    cases c with
    | Fixed => trivial
    | Var => simpa [RuleBinding.Source.bound, RuleContract.CellFits, RuleRound.initialSlots] using fits
  · intro c h
    rw [l.head] at h
    have hm : c ∈ (cells r.head).map (cell code slot) := by
      simpa [patternOf, cells] using h
    obtain ⟨v | x, present, rfl⟩ := List.mem_map.mp hm
    · trivial
    · exact bound x (hs (List.mem_filterMap.mpr ⟨.var x, present, rfl⟩))
  · rw [l.checks]
    intro f h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact bound g.1 (fs g hg)

private theorem size_eq {d : RuleJoin.Domain} {body : List Pattern}
    {i : Nat} {start last : Slots} (h : RuleJoin.Reaches d body i start last) :
    last.val.length = start.val.length := by
  induction body generalizing i start with
  | nil =>
    change last = start at h
    rw [h]
  | cons _ _ ih =>
    obtain ⟨_, _, _, binds, tail⟩ := h
    exact (ih tail).trans binds.1

private theorem finish {last : Slots} (v : RuleRound.ValidRule p)
    (path : Reached code known p last) (tags : Slice U8) :
    ∃ d, RuleHead.Completed p.head p.filters.val last tags d := by
  have ok := v.2.resize (size_eq path)
  obtain ⟨d, h⟩ := Aeneas.Std.WP.spec_exists (RuleHead.evaluate_correct p.head
    (alloc.vec.Vec.deref p.filters) last tags ok.head
    (by simpa [alloc.vec.Vec.deref] using ok.filters))
  exact ⟨d, by simpa [alloc.vec.Vec.deref] using h⟩

def closure (seed : List RDF.Quad) (rs : List Rule) : List RDF.Quad :=
  RDF.Rules.evaluate seed (clauses (instances (domain seed rs) rs))

private theorem inside (q : RDF.Quad) (h : q ∈ closure seed rs) : Inside (domain seed rs) q :=
  consequence_inside ((closure_exact _ _ _).mp h)

theorem closed (law : Codec (domain seed rs) tags code) (ok : valid rs)
    (hc : Compiled code rs program) (out : Row)
    (step : RuleRound.Ready program tags ((closure seed rs).map (encode code)) out) :
    out ∈ (closure seed rs).map (encode code) := by
  obtain ⟨p, hp, last, path, done⟩ := step
  obtain ⟨r, hr, slot, l⟩ := hc.2 p hp
  obtain ⟨σ, hs, ⟨b, body, sub⟩, ag⟩ := readback law inside hr l path
  obtain ⟨pass, q, head, rfl⟩ := ((completion law ok hr l hs ag done).1 out).mp rfl
  exact List.mem_map.mpr ⟨q, (closure_exact _ _ _).mpr
    ((consequence_model seed rs).2 r hr σ hs b q
      ((instance_iff _ _ _ _).mpr ⟨pass, body, head⟩)
      (fun f h => (closure_exact _ _ _).mp (sub h))), rfl⟩

theorem rejection (law : Codec (domain seed rs) tags code) (ok : valid rs)
    (hc : Compiled code rs program) :
    BadHead seed rs ↔ ∃ e, e ≠ .Done ∧
      RuleRound.Rejected program tags ((closure seed rs).map (encode code)) e := by
  constructor
  · rintro ⟨r, hr, σ, hs, b, hi, holds⟩
    obtain ⟨pass, body, head⟩ := (instance_iff _ _ _ _).mp hi
    obtain ⟨p, hp, slot, l⟩ := hc.1 r hr
    have v := valid_program ok hc hp
    obtain ⟨last, path, ag⟩ := realize law inside hr l v hs
      ⟨b, body, fun f h => (closure_exact _ _ _).mpr (holds f h)⟩
    obtain ⟨d, done⟩ := finish v path tags
    exact ⟨_, (completion law ok hr l hs ag done).2.mpr ⟨pass, head⟩, p, hp, last, d, path, done, rfl⟩
  · rintro ⟨_, ne, p, hp, last, d, path, done, rfl⟩
    obtain ⟨r, hr, slot, l⟩ := hc.2 p hp
    obtain ⟨σ, hs, ⟨b, body, sub⟩, ag⟩ := readback law inside hr l path
    obtain ⟨pass, head⟩ := (completion law ok hr l hs ag done).2.mp ne
    exact ⟨r, hr, σ, hs, b, (instance_iff _ _ _ _).mpr ⟨pass, body, head⟩,
      fun f h => (closure_exact _ _ _).mp (sub h)⟩

variable {initial result : List Row}

private theorem seeds (input : ∀ row, row ∈ initial ↔ row ∈ seed.map (encode code))
    (rs : List Rule) : initial ⊆ (closure seed rs).map (encode code) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((input x).mp hx)
  exact List.mem_map.mpr ⟨q, (closure_exact _ _ _).mpr ((consequence_model seed rs).1 q hq), rfl⟩

/-- The two least closures coincide as sets. For completeness intersect the
decoded Rust result with the RDF consequence relation so out-of-domain
aliases cannot supply any premises. -/
theorem least_exact (law : Codec (domain seed rs) tags code) (ok : valid rs)
    (hc : Compiled code rs program)
    (input : ∀ row, row ∈ initial ↔ row ∈ seed.map (encode code))
    (least : RuleSaturation.Least program tags initial result) (out : Row) :
    out ∈ result ↔ ∃ q, consequence seed rs q ∧ encode code q = out := by
  constructor
  · intro h
    have incl : out ∈ (closure seed rs).map (encode code) :=
      least.minimum (· ∈ (closure seed rs).map (encode code))
        (fun _ sub x step => closed law ok hc x (RuleRound.ready_mono (fun _ h => sub _ h) step))
        (fun _ h => seeds input rs h) out h
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp incl
    exact ⟨q, (closure_exact _ _ _).mp hq, eq⟩
  · rintro ⟨q, hq, rfl⟩
    have model : Satisfies seed rs (fun t => consequence seed rs t ∧ encode code t ∈ result) := by
      refine ⟨fun t ht => ⟨(consequence_model seed rs).1 t ht,
        least.seeds ((input _).mpr (List.mem_map_of_mem ht))⟩, ?_⟩
      intro r hr σ hs b t hi prem
      refine ⟨(consequence_model seed rs).2 r hr σ hs b t hi (fun x h => (prem x h).1), ?_⟩
      obtain ⟨pass, body, head⟩ := (instance_iff _ _ _ _).mp hi
      obtain ⟨p, hp, slot, l⟩ := hc.1 r hr
      have v := valid_program ok hc hp
      obtain ⟨last, path, ag⟩ := realize law (known := b)
        (fun x h => consequence_inside (prem x h).1) hr l v hs ⟨b, body, List.Subset.refl _⟩
      obtain ⟨d, done⟩ := finish v path tags
      have emit := ((completion law ok hr l hs ag done).1 (encode code t)).mpr ⟨pass, t, head, rfl⟩
      rw [emit] at done
      apply least.closed (b.map (encode code)) _ _ ⟨p, hp, last, path, done⟩
      intro x h
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      exact (prem f hf).2
    exact (hq _ model).2

/-- A successful Rust run returns exactly the new rows. On an invalid
reachable head both semantics fail, without specifying the partial log. -/
def Exact (seed : List RDF.Quad) (rs : List Rule) (code : Code) (initial : List Row)
    (status : join.Status) (inferred : List Row) : Prop :=
  match build seed rs with
  | none => status ≠ .Done
  | some facts => status = .Done ∧ inferred.Nodup ∧
    (∀ row, row ∈ inferred ↔ row ∈ facts.map (encode code) ∧ row ∉ initial) ∧
    (∀ q, Inside (domain seed rs) q →
      (encode code q ∈ initial ++ inferred ↔ consequence seed rs q))

theorem checked_exact {I F S P : Type} {api : frontier.FactSet F I}
    {members : F → Row → Prop} {pending : I → List Row}
    {m : relation.BucketStore S U32} {n : relation.BucketStore P RuleRelation.Pair}
    {one : S → U32 → List Nat} {two : P → RuleRelation.Pair → List Nat}
    (facts : RuleFrontier.FactsContract api members pending)
    (single : RuleRelation.StoreContract m one) (pair : RuleRelation.StoreContract n two)
    (program : Slice Program) (tags : Slice U8) (initial : Slice Row)
    (seed : List RDF.Quad) (rs : List Rule) (code : Code)
    (ok : valid rs) (law : Codec (domain seed rs) tags code) (hc : Compiled code rs program.val)
    (input : ∀ row, row ∈ initial.val ↔ row ∈ seed.map (encode code))
    (capacity : (closure seed rs).length ≤ Usize.max) :
    saturation.checked api m n program tags initial ⦃ r =>
      match r with
      | none => False
      | some result => Exact seed rs code initial.val result.1.status result.1.inferred.val ⦄ := by
  unfold saturation.checked
  apply Aeneas.Std.WP.spec_bind (RuleContract.accepts_correct program)
  intro accepted check
  have yes := check.mpr (fun _ h => admitted ok hc h)
  subst accepted
  apply Aeneas.Std.WP.spec_bind (RuleSaturation.run_checked facts single pair program tags
    (fun _ h => valid_program ok hc h) initial ((closure seed rs).map (encode code))
    (by simpa using capacity) (seeds input rs) (closed law ok hc))
  intro res proof
  rw [Aeneas.Std.WP.spec_ok]
  change Exact seed rs code initial.val res.1.status res.1.inferred.val
  unfold Exact
  cases verdict : build seed rs with
  | none =>
    intro success
    have bad := ((rejection_exact _ _).mp verdict).resolve_left (by simp [ok])
    obtain ⟨e, ne, failure⟩ := (rejection law ok hc).mp bad
    apply (proof.2 success).1 e ne
    apply RuleRound.rejection_mono _ failure
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact (least_exact law ok hc input (proof.1.least success) _).mpr
      ⟨q, (closure_exact _ _ _).mp hq, rfl⟩
  | some answer =>
    have success : res.1.status = .Done := by
      by_contra ne
      obtain ⟨rows, sub, _, bad⟩ := proof.1.error ne
      have err := (rejection law ok hc).mpr ⟨_, ne, RuleRound.rejection_mono sub bad⟩
      have impossible := (rejection_exact _ _).mpr (.inr err)
      rw [verdict] at impossible
      contradiction
    have eq := least_exact law ok hc input (proof.1.least success)
    obtain ⟨_, nd, fresh⟩ := proof.2 success
    refine ⟨success, nd, ?_, ?_⟩
    · intro x
      rw [List.mem_map]
      simp only [(build_exact _ _ _ verdict).2, ← eq x, List.mem_append]
      exact ⟨fun h => ⟨.inr h, fresh x h⟩, fun h => h.1.resolve_left h.2⟩
    · intro q hq
      rw [eq]
      constructor
      · rintro ⟨t, ht, same⟩
        exact encode_inj law (consequence_inside ht) hq same ▸ ht
      · exact fun h => ⟨q, h, rfl⟩

/-- info: 'RdfRefinement.checked_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_exact

end RdfRefinement
