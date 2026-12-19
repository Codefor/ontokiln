import Std

/-!
Ground positive-rule materialization. The specification only talks about facts
and rule closure. The executable model represents the scheduler in
`v4_materialize.rs`, not RDF parsing, grounding, or production Rust semantics.
-/

namespace Materialization

variable {Fact : Type}

structure Rule (Fact : Type) where
  body : List Fact
  head : Fact

def Within (xs ys : List Fact) : Prop := ∀ ⦃x⦄, x ∈ xs → x ∈ ys

def Ready (rules : List (Rule Fact)) (known : List Fact) (head : Fact) : Prop :=
  ∃ r ∈ rules, r.head = head ∧ Within r.body known

/-- Independent specification: the smallest rule-closed superset of the seed. -/
def Closed (rules : List (Rule Fact)) (facts : Fact → Prop) : Prop :=
  ∀ r ∈ rules, (∀ f ∈ r.body, facts f) → facts r.head

def LeastClosure (rules : List (Rule Fact)) (seed result : List Fact) : Prop :=
  Within seed result ∧ Closed rules (· ∈ result) ∧
    ∀ facts : Fact → Prop, Closed rules facts → (∀ f ∈ seed, facts f) →
      ∀ f ∈ result, facts f

/-- Recompute only heads affected by changed facts. Every clean head has
clean premises, including in cycles. Both directions of leastness matter:
no stale clean fact survives and no alternative proof is lost. -/
theorem partition_rebuild (rules : List (Rule Fact)) (old seed previous result : List Fact)
    (dirty : Fact → Bool) (before : LeastClosure rules old previous)
    (unchanged : ∀ f, dirty f = false → (f ∈ old ↔ f ∈ seed))
    (isolated : ∀ r ∈ rules, dirty r.head = false → ∀ f ∈ r.body, dirty f = false)
    (rebuilt : LeastClosure (rules.filter fun r => dirty r.head)
      (seed ++ previous.filter fun f => !dirty f) result) :
    LeastClosure rules seed result := by
  have transfer (facts : Fact → Prop) (closed : Closed rules facts)
      (seeds : ∀ f ∈ seed, facts f) (f : Fact) (hf : f ∈ previous) (clean : dirty f = false) :
      facts f := by
    refine before.2.2 (fun x => dirty x = false → facts x) ?_ ?_ f hf clean
    · intro r hr body h
      exact closed r hr (fun x hx => body x hx (isolated r hr h x hx))
    · exact fun x hx h => seeds x ((unchanged x h).mp hx)
  have reverse : ∀ f ∈ result, dirty f = false → f ∈ previous := by
    refine rebuilt.2.2 (fun f => dirty f = false → f ∈ previous) ?_ ?_
    · intro r hr _ clean
      exact False.elim (by simpa [clean] using (List.mem_filter.mp hr).2)
    · intro x hx h
      rcases List.mem_append.mp hx with given | cached
      · exact before.1 ((unchanged x h).mpr given)
      · exact (List.mem_filter.mp cached).1
  refine ⟨fun _ h => rebuilt.1 (List.mem_append.mpr (.inl h)), ?_, ?_⟩
  · intro r hr body
    cases h : dirty r.head with
    | true => exact rebuilt.2.1 r (List.mem_filter.mpr ⟨hr, h⟩) body
    | false =>
      have prev := before.2.1 r hr (fun x hx => reverse x (body x hx) (isolated r hr h x hx))
      exact rebuilt.1 (List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨prev, by simp [h]⟩)))
  · intro facts closed seeds
    refine rebuilt.2.2 facts (fun r hr => closed r (List.mem_filter.mp hr).1) ?_
    intro f hf
    rcases List.mem_append.mp hf with given | cached
    · exact seeds f given
    · obtain ⟨prev, clean⟩ := List.mem_filter.mp cached
      exact transfer facts closed seeds f prev (by simpa using clean)

section Executable
variable [DecidableEq Fact]

def has (facts : List Fact) (f : Fact) : Bool := decide (f ∈ facts)

def normalize (domain facts : List Fact) : List Fact := domain.filter (has facts)

/-- A ground instance is visited when all its body facts are known and at
least one body occurrence is from the newest delta. -/
def viaDelta (rules : List (Rule Fact)) (previous known : List Fact) (head : Fact) : Bool :=
  rules.any fun r => decide (r.head = head) && r.body.all (has known) &&
    r.body.any (fun f => !(has previous f))

def round (domain : List Fact) (rules : List (Rule Fact))
    (previous known : List Fact) : List Fact :=
  domain.filter fun f => has known f || viaDelta rules previous known f

def iterate (domain : List Fact) (rules : List (Rule Fact)) :
    Nat → List Fact → List Fact → Option (List Fact)
  | 0, _, _ => none
  | fuel + 1, previous, known =>
    let next := round domain rules previous known
    if next = known then some known else iterate domain rules fuel known next

def materialize (domain : List Fact) (rules : List (Rule Fact)) (seed : List Fact) :
    Option (List Fact) :=
  iterate domain rules (domain.length + 1) [] (normalize domain seed)

@[simp] private theorem has_eq_true {facts : List Fact} {f : Fact} :
    has facts f = true ↔ f ∈ facts := by simp [has]

private theorem mem_viaDelta (rules : List (Rule Fact)) (previous known : List Fact) (f : Fact) :
    viaDelta rules previous known f = true ↔
      ∃ r ∈ rules, r.head = f ∧ Within r.body known ∧ ∃ x ∈ r.body, x ∉ previous := by
  simp [viaDelta, Within, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, has, and_assoc]

private theorem mem_round (domain : List Fact) (rules : List (Rule Fact))
    (previous known : List Fact) (f : Fact) :
    f ∈ round domain rules previous known ↔ f ∈ domain ∧
      (f ∈ known ∨ ∃ r ∈ rules, r.head = f ∧ Within r.body known ∧
        ∃ x ∈ r.body, x ∉ previous) := by
  simp [round, List.mem_filter, Bool.or_eq_true, mem_viaDelta]

private theorem norm_filter (domain : List Fact) (p : Fact → Bool) :
    normalize domain (domain.filter p) = domain.filter p := by
  unfold normalize
  apply List.filter_congr
  intro f hf
  cases hp : p f <;> simp [has, hf, hp]

private theorem known_in {domain known : List Fact} (norm : normalize domain known = known) :
    Within known domain := by
  intro f hf
  rw [← norm] at hf
  exact (List.mem_filter.mp hf).1

omit [DecidableEq Fact] in
private theorem filter_sublist_filter (domain : List Fact) (p q : Fact → Bool)
    (inc : ∀ f ∈ domain, p f = true → q f = true) :
    (domain.filter p).Sublist (domain.filter q) := by
  induction domain with
  | nil => exact .slnil
  | cons f rest ih =>
    have hRest := ih (fun x hx => inc x (List.mem_cons_of_mem _ hx))
    cases hp : p f <;> cases hq : q f
    · simpa [hp, hq] using hRest
    · simpa [hp, hq] using hRest.cons f
    · have hf := inc f (by simp) hp
      rw [hq] at hf
      contradiction
    · simpa [hp, hq] using hRest.cons_cons f

/-- One semi-naive round makes the same set of facts available as one naive
round once every rule enabled in the previous set is already processed. -/
theorem round_eq_naive (domain : List Fact) (rules : List (Rule Fact)) (previous known : List Fact)
    (cover : ∀ r ∈ rules, r.head ∈ domain)
    (norm : normalize domain known = known)
    (processed : ∀ f, Ready rules previous f → f ∈ known) (f : Fact) :
    f ∈ round domain rules previous known ↔ f ∈ known ∨ Ready rules known f := by
  rw [mem_round]
  constructor
  · rintro ⟨_, present | ⟨r, hr, out, body, _⟩⟩
    · exact .inl present
    · exact .inr ⟨r, hr, out, body⟩
  · rintro (present | ⟨r, hr, rfl, body⟩)
    · exact ⟨known_in norm present, .inl present⟩
    · refine ⟨cover r hr, ?_⟩
      by_cases allBefore : Within r.body previous
      · exact .inl (processed _ ⟨r, hr, rfl, allBefore⟩)
      · have someNew : ∃ x ∈ r.body, x ∉ previous := by
          apply Classical.byContradiction
          intro noneNew
          apply allBefore
          intro x hx
          by_cases before : x ∈ previous
          · exact before
          · exact False.elim (noneNew ⟨x, hx, before⟩)
        exact .inr ⟨r, hr, rfl, body, someNew⟩

private structure Invariant (domain : List Fact) (rules : List (Rule Fact))
    (seed previous known : List Fact) : Prop where
  norm : normalize domain known = known
  kept : Within seed known
  processed : ∀ f, Ready rules previous f → f ∈ known
  sound : ∀ facts : Fact → Prop, Closed rules facts → (∀ f ∈ seed, facts f) →
    ∀ f ∈ known, facts f

private theorem advance {domain : List Fact} {rules : List (Rule Fact)}
    {seed previous known : List Fact}
    (cover : ∀ r ∈ rules, r.head ∈ domain) (inv : Invariant domain rules seed previous known) :
    Invariant domain rules seed known (round domain rules previous known) := by
  have spec := round_eq_naive domain rules previous known cover inv.norm inv.processed
  refine ⟨norm_filter _ _, fun _ h => (spec _).mpr (.inl (inv.kept h)),
    fun f h => (spec f).mpr (.inr h), ?_⟩
  intro facts closed seedFacts f hf
  rcases (spec f).mp hf with present | ⟨r, hr, rfl, body⟩
  · exact inv.sound facts closed seedFacts f present
  · exact closed r hr (fun _ h => inv.sound facts closed seedFacts _ (body h))

private theorem growth {domain : List Fact} {rules : List (Rule Fact)} {previous known : List Fact}
    (norm : normalize domain known = known)
    (changed : round domain rules previous known ≠ known) :
    known.length < (round domain rules previous known).length := by
  have sub : (normalize domain known).Sublist (round domain rules previous known) := by
    apply filter_sublist_filter
    intro f _ hf
    change (has known f || viaDelta rules previous known f) = true
    simp [hf]
  rw [norm] at sub
  exact Nat.lt_of_le_of_ne sub.length_le (fun same => changed (sub.eq_of_length same).symm)

private theorem iterate_correct {domain : List Fact} {rules : List (Rule Fact)}
    {seed : List Fact} (cover : ∀ r ∈ rules, r.head ∈ domain)
    (fuel : Nat) (previous known : List Fact) (enough : domain.length - known.length < fuel)
    (inv : Invariant domain rules seed previous known) :
    ∃ result, iterate domain rules fuel previous known = some result ∧ LeastClosure rules seed result := by
  induction fuel generalizing previous known with
  | zero => omega
  | succ fuel ih =>
    let next := round domain rules previous known
    have nextInv := advance cover inv
    by_cases same : next = known
    · refine ⟨known, ?_, inv.kept, ?_, inv.sound⟩
      · change (if next = known then some known else iterate domain rules fuel known next) = some known
        rw [ite_eq_left same]
      · intro r hr body
        rw [← same]
        exact nextInv.processed _ ⟨r, hr, rfl, body⟩
    · have strict := growth inv.norm same
      have upper : next.length ≤ domain.length := (List.filter_sublist).length_le
      have enough' : domain.length - next.length < fuel := by
        change known.length < next.length at strict
        omega
      obtain ⟨result, h, least⟩ := ih known next enough' nextInv
      refine ⟨result, ?_, least⟩
      change (if next = known then some known else iterate domain rules fuel known next) = some result
      rwa [ite_eq_right same]

/-- With a finite domain containing the seed and rule heads, and nonempty
rule bodies as required by the positive Rule IR, the model terminates and
returns exactly the least closure. The fuel is a proven bound, not a cutoff. -/
theorem materialize_returns_least_closure (domain : List Fact) (rules : List (Rule Fact))
    (seed : List Fact) (seedCovered : Within seed domain)
    (headsCovered : ∀ r ∈ rules, r.head ∈ domain)
    (positiveBodies : ∀ r ∈ rules, r.body ≠ []) :
    ∃ result, materialize domain rules seed = some result ∧ LeastClosure rules seed result := by
  unfold materialize
  apply iterate_correct headsCovered
  · omega
  · refine ⟨norm_filter _ _, ?_, ?_, ?_⟩
    · intro f hf
      simp [normalize, seedCovered hf, hf]
    · rintro f ⟨r, hr, _, body⟩
      cases h : r.body with
      | nil => exact False.elim (positiveBodies r hr h)
      | cons x xs => exact False.elim (List.not_mem_nil (body (by simp [h] : x ∈ r.body)))
    · intro facts _ seedFacts f hf
      exact seedFacts f (by simpa [normalize] using (List.mem_filter.mp hf).2)

/-- Cross-snapshot reuse for a fixed ground program. Only a complete old
closure is a processed frontier. An assertion losing its last document
breaks the inclusion premise, even if it once had a recursive proof. -/
theorem resume_returns_least_closure (domain : List Fact) (rules : List (Rule Fact))
    (old seed previous : List Fact) (complete : LeastClosure rules old previous)
    (growing : Within old seed) (covered : Within seed domain)
    (saved : Within previous domain) (heads : ∀ r ∈ rules, r.head ∈ domain) :
    ∃ result, iterate domain rules (domain.length + 1) previous
      (normalize domain (previous ++ seed)) = some result ∧ LeastClosure rules seed result := by
  apply iterate_correct heads
  · omega
  · refine ⟨norm_filter _ _, ?_, ?_, ?_⟩
    · intro f hf
      simp [normalize, covered hf, hf]
    · rintro _ ⟨r, hr, rfl, body⟩
      have h := complete.2.1 r hr (fun _ hf => body hf)
      simp [normalize, saved h, h]
    · intro facts closed seedFacts f hf
      have member : f ∈ previous ++ seed := has_eq_true.mp (List.mem_filter.mp hf).2
      rcases List.mem_append.mp member with before | fresh
      · exact complete.2.2 facts closed (fun x hx => seedFacts x (growing hx)) f before
      · exact seedFacts f fresh

-- The added second premise must join with an old conclusion in the first round.
#guard iterate [0, 1, 2, 3] [⟨[0], 1⟩, ⟨[1, 2], 3⟩] 5 [0, 1] [0, 1, 2] ==
  some [0, 1, 2, 3]
-- A cyclic old conclusion must be discarded after removing its support.
#guard materialize [0, 1, 2] [⟨[0], 1⟩, ⟨[1], 2⟩, ⟨[2], 1⟩] ([] : List Nat) == some []

end Executable

-- The second premise is new in the second round. Looking only at the first
-- pivot would miss the derived fact 3. A cycle must not create fact 4.
#guard materialize [0, 1, 2, 3, 4] [⟨[1], 2⟩, ⟨[0, 2], 3⟩, ⟨[4], 4⟩] [0, 1] ==
  some [0, 1, 2, 3]
#guard materialize [0, 1] [⟨[0], 1⟩, ⟨[1], 0⟩] ([] : List Nat) == some []

end Materialization
