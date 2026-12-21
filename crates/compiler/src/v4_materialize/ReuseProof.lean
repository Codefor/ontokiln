import DecisionRust
import src.engine.ContractDecisions
import crates.compiler.src.v4_materialize

namespace CoreV4.AP14

open Materialization

theorem hit (id fmt digest : String) (base : Option String)
    (id' fmt' digest' : String) (base' : Option String) (actual : String) :
    (Captured.reuse id fmt digest base id' fmt' digest' base' && Captured.fresh actual digest') =
    (ContractDecisions.reusable (decide (id = id')) (decide (fmt = fmt'))
      (decide (digest = digest')) (decide (base = base')) && decide (actual = digest')) := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.reuse, Captured.fresh, ContractDecisions.reusable, and_assoc]

theorem unchanged_recipe (current old : String) (removed : Nat) :
    (!Captured.recipeChanged current old && !Captured.recompute removed) = true ↔
      current = old ∧ removed = 0 := by
  simp [Captured.recipeChanged, Captured.recompute]

/-- For a ground rule the body predicate filter over-approximates every
premise (a variable predicate invalidates its head unconditionally). -/
def propagate {α : Type} [DecidableEq α] (seen : List α) (r : Rule α) : List α :=
  if r.body.any (fun x => decide (x ∈ seen)) && decide (r.head ∉ seen)
  then r.head :: seen else seen

theorem sweep_grows {α : Type} [DecidableEq α] (rs : List (Rule α)) (seen : List α) :
    seen.length ≤ (rs.foldl propagate seen).length := by
  induction rs generalizing seen with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    refine Nat.le_trans ?_ (ih (propagate seen r))
    unfold propagate
    split <;> simp

/-- Only insertion is possible. An unchanged size certifies every dependency
even if its consumer appeared earlier than its producer in the pass. -/
theorem fixed {α : Type} [DecidableEq α] (rs : List (Rule α)) (seen : List α)
    (stable : (rs.foldl propagate seen).length = seen.length) :
    ∀ r ∈ rs, ∀ x ∈ r.body, x ∈ seen → r.head ∈ seen := by
  induction rs with
  | nil => simp
  | cons r rest ih =>
    have step := sweep_grows rest (propagate seen r)
    rw [List.foldl_cons] at stable
    have same : propagate seen r = seen := by
      rw [stable] at step
      unfold propagate at step ⊢
      split <;> simp_all only [↓reduceIte, List.length_cons] <;> omega
    rw [same] at stable
    intro t ht x hx present
    rcases List.mem_cons.mp ht with eq | later
    · subst t
      by_cases member : r.head ∈ seen
      · exact member
      · have trigger : r.body.any (fun y => decide (y ∈ seen)) = true :=
          List.any_eq_true.mpr ⟨x, hx, by simpa using present⟩
        have size := congrArg List.length same
        simp [propagate, trigger, member] at size
    · exact ih stable t later x hx present

/-- Dirty includes changed assertions. At the last sweep, every rule
reading a dirty fact has a dirty head. No assumption about the result of
the partial saturation is needed. Facts here are already remapped. -/
theorem rederive {α : Type} [DecidableEq α] (domain : List α)
    (rules : List (Rule α)) (old seed previous affected : List α)
    (dirty : α → Bool) (marks : ∀ x, dirty x = true ↔ x ∈ affected)
    (prior : LeastClosure rules old previous)
    (removed : ∀ x ∈ old, x ∉ seed → dirty x = true)
    (added : ∀ x ∈ seed, x ∉ old → dirty x = true)
    (stable : (rules.foldl propagate affected).length = affected.length)
    (newIn : Within seed domain) (oldIn : Within previous domain)
    (heads : ∀ r ∈ rules, r.head ∈ domain) (positive : ∀ r ∈ rules, r.body ≠ []) :
    ∃ result, materialize domain (rules.filter fun r => Captured.active (dirty r.head))
      (seed ++ previous.filter fun x => Captured.keep (dirty x)) = some result ∧
      LeastClosure rules seed result := by
  unfold Captured.active Captured.keep
  have covered : Within (seed ++ previous.filter fun x => !dirty x) domain := by
    intro x hx
    rcases List.mem_append.mp hx with fresh | saved
    · exact newIn fresh
    · exact oldIn (List.mem_filter.mp saved).1
  obtain ⟨result, done, least⟩ := materialize_returns_least_closure domain
    (rules.filter fun r => dirty r.head) _ covered
    (fun r hr => heads r (List.mem_filter.mp hr).1)
    (fun r hr => positive r (List.mem_filter.mp hr).1)
  refine ⟨result, done, partition_rebuild rules old seed previous result dirty prior ?_ ?_ least⟩
  · intro x hx
    constructor
    · intro prev
      by_cases h : x ∈ seed
      · exact h
      · have := removed x prev h
        simp [hx] at this
    · intro fresh
      by_cases h : x ∈ old
      · exact h
      · have := added x fresh h
        simp [hx] at this
  · intro r hr clean x hx
    cases h : dirty x with
    | false => rfl
    | true =>
      have := (marks r.head).mpr (fixed rules affected stable r hr x hx ((marks x).mp h))
      simp [clean] at this

theorem counter14 : Captured.reuse "a" "ttl" "d" (some "one") "a" "ttl" "d" (some "two") = false := by decide

/-- IDs are positions in the merged ordered dictionary. A missing named
graph must be treated as a removed row, never as the default graph. -/
theorem remap (words : List String) (t : String) (id : Nat) (below : id < 4294967295)
    (bounded : words.length < 4294967295) :
    let newId := if t ∈ words then words.idxOf t else 4294967295
    (Captured.mapped id newId 4294967295 = true ↔ t ∈ words) ∧
    (t ∈ words → words[newId]? = some t) := by
  by_cases h : t ∈ words
  · have i := List.idxOf_lt_length_iff.mpr h
    simp [Captured.mapped,h, List.getElem?_eq_getElem i, List.getElem_idxOf i]
    omega
  · simp [h, Captured.mapped]
    omega

variable {α : Type} [DecidableEq α]

def recover (hit : Nat → Bool) (old fresh : List (Nat × α)) :=
  fresh.filter (fun p => !hit p.1) ++ old.filter (fun p => Captured.restore true (hit p.1))

omit [DecidableEq α] in
/-- Fresh and saved occurrences share physical spellings, not numeric term IDs.
A hit compares the same numbered slot with the same bytes and parse options. -/
theorem documents (hit : Nat → Bool) (old fresh : List (Nat × α))
    (matched : ∀ i, hit i → ∀ q, (i,q) ∈ old ↔ (i,q) ∈ fresh) (i : Nat) (q : α) :
    (i,q) ∈ recover hit old fresh ↔ (i,q) ∈ fresh := by
  cases h : hit i with
  | false => simp [recover, h, Captured.restore]
  | true => simp [recover, h, Captured.restore, matched i h]

theorem assertions (hit : Bool) : Captured.restore false hit = false := rfl

def added (seed previous : List α) := seed.filter fun x => decide (x ∉ previous)
def removed (old seed : List α) := old.filter fun x => decide (x ∉ seed)
def promoted (old seed previous : List α) :=
  seed.filter fun x => decide (x ∈ previous ∧ x ∉ old)

theorem mark_changes (old seed previous : List α) (x : α) :
    x ∈ removed old seed ++ promoted old seed previous ++ added seed previous ↔
      (x ∈ old ∧ x ∉ seed) ∨ (x ∈ seed ∧ x ∉ old) ∨ (x ∈ seed ∧ x ∉ previous) := by
  simp [added, removed, promoted]
  grind

theorem first_delta (seed previous : List α) (indexed : α → Bool) (x : α) :
    x ∈ (added seed previous).filter (fun f => Captured.delta (indexed f)) ↔
      x ∈ seed ∧ x ∉ previous ∧ indexed x := by
  simp [added, Captured.delta, and_comm]

theorem insertion (domain : List α) (rules : List (Rule α)) (old seed previous : List α)
    (complete : LeastClosure rules old previous)
    (grow : Captured.recompute (removed old seed).length = false)
    (covered : Within seed domain) (saved : Within previous domain)
    (heads : ∀ r ∈ rules, r.head ∈ domain) :
    ∃ result, iterate domain rules (domain.length+1) previous
      (normalize domain (previous ++ seed)) = some result ∧ LeastClosure rules seed result := by
  apply resume_returns_least_closure domain rules old seed previous complete _ covered saved heads
  intro x hx
  apply Classical.byContradiction
  intro missing
  have mem : x ∈ removed old seed := by simp [removed, hx, missing]
  simp [Captured.recompute, List.ne_nil_of_mem mem] at grow

theorem physical (rules : List (Rule α)) (seed full inc : List α)
    (direct : LeastClosure rules seed full) (incremental : LeastClosure rules seed inc)
    (docs : List (Nat × α)) (x : α) :
    let render := fun facts : List α => if x ∈ facts then
      some (decide (x ∈ seed), docs.filter (fun p => decide (p.2 = x))) else none
    render inc = render full := by
  have eq : x ∈ inc ↔ x ∈ full :=
    ⟨incremental.2.2 _ direct.2.1 (fun _ h => direct.1 h) x,
     direct.2.2 _ incremental.2.1 (fun _ h => incremental.1 h) x⟩
  simp [eq]

/-- The partition is safe for every ground instance when the predicate
sweep has stabilised. A variable body predicate forces its head dirty. -/
theorem deletion (domain : List α) (rules : List (Rule α)) (old seed previous : List α)
    (dirty : α → Bool) (complete : LeastClosure rules old previous)
    (includes : ∀ x ∈ removed old seed ++ promoted old seed previous ++ added seed previous,
      dirty x = true)
    (closed : ∀ r ∈ rules, ∀ x ∈ r.body, dirty x → dirty r.head)
    (covered : Within seed domain) (saved : Within previous domain)
    (heads : ∀ r ∈ rules, r.head ∈ domain) (positive : ∀ r ∈ rules, r.body ≠ []) :
    ∃ result, materialize domain (rules.filter fun r => Captured.active (dirty r.head))
        (seed ++ previous.filter fun x => Captured.keep (dirty x)) = some result ∧
        LeastClosure rules seed result := by
  unfold Captured.active Captured.keep
  have inDomain : Within (seed ++ previous.filter fun x => !dirty x) domain := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact covered h
    · exact saved (List.mem_filter.mp h).1
  obtain ⟨r, done, least⟩ := materialize_returns_least_closure domain
    (rules.filter fun r => dirty r.head) _ inDomain
    (fun r h => heads r (List.mem_filter.mp h).1)
    (fun r h => positive r (List.mem_filter.mp h).1)
  refine ⟨r,done,partition_rebuild rules old seed previous r dirty complete ?_ ?_ least⟩
  · intro f clean
    have marked := fun h => includes f ((mark_changes old seed previous f).mpr h)
    grind
  · intro rule hr clean x hx
    have := closed rule hr x hx
    grind

/-- Project grounded dependencies to predicate IDs. The extra sentinel is
always dirty, so a variable predicate also schedules its fixed head. -/
def dependency (pred : α → Nat) (variableAt : Rule α → α → Bool) (r : Rule α) :
    Rule (Option Nat) :=
  ⟨r.body.map fun f => if variableAt r f then none else some (pred f), some (pred r.head)⟩

omit [DecidableEq α] in
theorem affected (pred : α → Nat) (variableAt : Rule α → α → Bool)
    (rules : List (Rule α)) (marks : List (Option Nat)) (wild : none ∈ marks)
    (stable : ((rules.map (dependency pred variableAt)).foldl propagate marks).length = marks.length)
    (r : Rule α) (hr : r ∈ rules) (x : α) (hx : x ∈ r.body) (dirty : some (pred x) ∈ marks) :
    some (pred r.head) ∈ marks := by
  apply fixed _ _ stable (dependency pred variableAt r) (List.mem_map_of_mem hr)
    (if variableAt r x then none else some (pred x))
  · exact List.mem_map.mpr ⟨x,hx,rfl⟩
  · split <;> assumption

theorem partition_result (domain : List α) (rules : List (Rule α))
    (old seed previous : List α) (pred : α → Nat) (variableAt : Rule α → α → Bool)
    (marks : List (Option Nat)) (complete : LeastClosure rules old previous)
    (start : Within (none :: (removed old seed ++ promoted old seed previous ++
      added seed previous).map (some ∘ pred)) marks)
    (stable : ((rules.map (dependency pred variableAt)).foldl propagate marks).length = marks.length)
    (covered : Within seed domain) (saved : Within previous domain)
    (heads : ∀ r ∈ rules, r.head ∈ domain) (positive : ∀ r ∈ rules, r.body ≠ []) :
    let dirty := fun x => decide (some (pred x) ∈ marks)
    ∃ result, materialize domain (rules.filter fun r => Captured.active (dirty r.head))
        (seed ++ previous.filter fun x => Captured.keep (dirty x)) = some result ∧
        LeastClosure rules seed result := by
  apply deletion domain rules old seed previous _ complete _ _ covered saved heads positive
  · intro x hx
    exact decide_eq_true (start (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩)))
  · intro r hr x hx dirty
    exact decide_eq_true (affected pred variableAt rules marks (start (by simp))
      stable r hr x hx (of_decide_eq_true dirty))

end CoreV4.AP14
