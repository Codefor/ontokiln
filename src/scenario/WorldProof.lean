import DecisionRust
import src.engine.Analysis
import src.engine.ContractDecisions

namespace CoreV4.AP13

theorem budget (previous choices cap : Nat) (nonempty : 0 < choices) :
    Captured.worldBudget previous choices cap = ContractDecisions.worldBudget previous choices cap := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.worldBudget, ContractDecisions.worldBudget, Nat.le_div_iff_mul_le nonempty,
    Nat.le_min]

theorem missing_world (seen worlds count : Nat) (missing : seen < worlds) :
    (if Captured.everyWorld seen worlds then count else 0) = 0 := by
  simp [Captured.everyWorld, Nat.ne_of_lt missing]

theorem cumulative (left a b : Nat) :
    (Captured.charge left a).bind (fun r => Captured.charge r b) =
      Captured.charge left (a + b) := by
  unfold Captured.charge
  by_cases ha : a ≤ left
  · by_cases hb : b ≤ left - a
    · simp [ha, hb, show a + b ≤ left by omega, Nat.sub_sub]
    · simp [ha, hb, show ¬ a + b ≤ left by omega]
  · simp [ha, show ¬ a + b ≤ left by omega]

def spend (left : Nat) : List Nat → Option Nat
  | [] => some left
  | n :: rest => (Captured.charge left n).bind fun remaining => spend remaining rest

/-- Apply independently to each of the eight additive report fields, across
all worlds including those with no returned solutions. -/
theorem all_worlds (charges : List Nat) (cap : Nat) :
    (spend cap charges).isSome = ProductAnalysis.fund charges cap ∧
    ((spend cap charges).isSome = true ↔ charges.sum ≤ cap) := by
  suffices h : (spend cap charges).isSome = ProductAnalysis.fund charges cap by
    exact ⟨h, by rw [h, ProductAnalysis.fund_iff]⟩
  induction charges generalizing cap with
  | nil => rfl
  | cons n rest ih =>
    by_cases ok : n ≤ cap <;> simp [spend, Captured.charge, ProductAnalysis.fund, ok, ih]

theorem counter13 : Captured.everyWorld 1 2 = false := by decide

open Scenario

theorem admission (axes limit values unique : Nat) :
    (Captured.worldRequest axes limit && Captured.domain unique values) = true ↔
      axes ≤ 128 ∧ limit ≥ 1 ∧ unique = values ∧ values > 0 := by
  simp [Captured.worldRequest, Captured.domain]
  omega

theorem injection (fixed domains : Nat) :
    Captured.inject fixed domains = false ↔ fixed = 0 ∧ domains = 0 := by
  simp [Captured.inject]

def allowed (a : Axis) :=
  match a.known with
  | some k => [k]
  | none => a.domain

def extend (acc : List World) (a : Axis) :=
  acc.flatMap fun w => (allowed a).map fun v => w ++ [(a.name,v)]

theorem enumerate (axes : List Axis) (acc : List World)
    (admitted : ∀ a ∈ axes, a.domain.Nodup ∧ ∀ k, a.known = some k → k ∈ a.domain) :
    axes.foldl extend acc =
      acc.flatMap (fun w => (worlds axes).map fun v => w ++ v) := by
  induction axes generalizing acc with
  | nil => simp [worlds]
  | cons a rest ih =>
    have eq : allowed a = a.domain.filter (fun v => a.known == none || a.known == some v) := by
      obtain ⟨nd,known⟩ := admitted a (by simp)
      cases h : a.known with
      | none => simp [allowed,h]; exact (List.filter_eq_self.mpr (by simp)).symm
      | some k =>
        have mem := known k h
        have one : a.domain.count k = 1 := by rw [nd.count];simp [mem]
        simp [allowed,h]
        have same : (a.domain.filter (fun v => k == v)).Perm [k] := by
          apply List.perm_iff_count.mpr
          intro x
          by_cases e : x = k
          · subst x; rw [List.count_filter (by simp),one];simp
          · rw [List.count_eq_zero_of_not_mem (by simp [Ne.symm e])];simp [Ne.symm e]
        symm; simpa using same
    rw [List.foldl_cons, ih _ (fun x hx => admitted x (by simp [hx]))]
    simp [extend, worlds, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, eq, Function.comp_def]

theorem every_completion (axes : List Axis)
    (admitted : ∀ a ∈ axes, a.domain.Nodup ∧ ∀ k, a.known = some k → k ∈ a.domain) :
    Exact (axes.foldl extend [[]]) (Legal axes) := by
  rw [enumerate axes _ admitted]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append]
  rw [show (fun v : World => v) = id by rfl, List.map_id]
  refine ⟨?_,worlds_exact _⟩
  induction axes with
  | nil => simp [worlds]
  | cons a rest ih =>
    simp only [worlds, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro v _
      rw [List.pairwise_map]
      exact (ih (fun x hx => admitted x (by simp [hx]))).imp (by simp)
    · apply List.Pairwise.imp _ ((admitted a (by simp)).1.filter _)
      simp
      grind

/-- Groups are keyed by every coordinate except the one under test.
Consecutive comparisons suffice, even when a domain has more than two
values. Zero multiplicity is represented by an absent bag entry. -/
def variation : List (Option Nat) → Bool
  | [] | [_] => false
  | a::b::xs => Captured.differences a b || variation (b::xs)

theorem detects (xs : List (Option Nat)) :
    variation xs = true ↔ ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b := by
  induction xs using variation.induct with
  | case1 => simp [variation]
  | case2 => simp [variation]
  | case3 a b xs ih =>
    rw [variation,Bool.or_eq_true,ih]
    simp only [Captured.differences,decide_eq_true_eq,List.mem_cons]
    by_cases e : a = b
    · subst a; simp
    · exact iff_of_true (.inl e) ⟨a, .inl rfl, b, .inr (.inl rfl), e⟩

theorem truth (xs : List Bool) :
    let n := (xs.filter id).length
    (n = 0 ↔ true ∉ xs) ∧ (n = xs.length ↔ false ∉ xs) ∧
      (0 < n ∧ n < xs.length ↔ true ∈ xs ∧ false ∈ xs) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have le := List.length_filter_le id xs
    cases a <;> simp at * <;> grind

theorem complete (states : List Nat) (ok : Nat) :
    states.all (fun s => Captured.completeWorld s ok) = true ↔
      ∀ s ∈ states, s = ok := by simp [Captured.completeWorld, List.all_eq_true]

theorem counter13axis : Captured.domain 2 2 = true := by decide

theorem domain_spec (n distinct : Nat) :
    Captured.domain distinct n = ContractDecisions.domainOK n distinct := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.domain, ContractDecisions.domainOK]
  grind

/-- A bag stores only positive counts. For a reported key at least one
positive count exists. Missing entries contribute to the minimum only. -/
def range (lo hi : Nat) : List Nat → Nat × Nat
  | [] => (lo,hi)
  | x::xs => range (min lo x) (max hi x) xs

private theorem extrema (lo hi : Nat) (xs : List Nat) :
    let r := range lo hi xs
    r.1 ∈ lo::xs ∧ r.2 ∈ hi::xs ∧ r.1 ≤ lo ∧ hi ≤ r.2 ∧
      ∀ x ∈ xs, r.1 ≤ x ∧ x ≤ r.2 := by
  induction xs generalizing lo hi with
  | nil => simp [range]
  | cons x xs ih =>
    have step := ih (min lo x) (max hi x)
    simp only [range, List.mem_cons] at *
    grind

theorem bounds (x : Nat) (xs : List Nat) (absent : Nat) :
    let counts := x::xs ++ List.replicate absent 0
    let low := if Captured.everyWorld (xs.length+1) counts.length then (range x x xs).1 else 0
    let high := (range x x xs).2
    low ∈ counts ∧ high ∈ counts ∧ (∀ n ∈ counts, low ≤ n ∧ n ≤ high) ∧
      (low > 0 ↔ 0 ∉ counts) := by
  have step := extrema x x xs
  cases absent <;> simp [Captured.everyWorld, List.mem_replicate] at * <;> grind

def witness : List (Nat × Option Nat) → Option (Nat × Nat)
  | [] | [_] => none
  | a::b::xs => if Captured.differences a.2 b.2 then some (a.1,b.1) else witness (b::xs)

theorem witness_indices (group : List (Nat × Option Nat)) (i j : Nat)
    (saved : witness group = some (i,j)) :
    ∃ u v, (i,u) ∈ group ∧ (j,v) ∈ group ∧ u ≠ v := by
  induction group using witness.induct with
  | case1 | case2 => simp [witness] at saved
  | case3 a b xs diff =>
    simp [witness,diff] at saved
    exact ⟨a.2,b.2,by grind,by grind,by simpa [Captured.differences] using diff⟩
  | case4 a b xs same ih =>
    rw [witness,ite_eq_right same] at saved
    obtain ⟨u,v,l,r,ne⟩ := ih saved
    exact ⟨u,v,List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r,ne⟩

theorem witness_exists (group : List (Nat × Option Nat)) :
    (witness group).isSome = variation (group.map Prod.snd) := by
  induction group using witness.induct with
  | case1 | case2 => rfl
  | case3 a b xs diff => simp [witness, variation, diff]
  | case4 a b xs same ih =>
    rw [witness,ite_eq_right same,ih]
    simp [variation, same]

open ProductAnalysis

/-- Instantiate the product report checker with the actual left-to-right
enumeration and remaining balances, including failed and empty worlds. -/
theorem report (axes : List Axis) (ask : Bool) (run : World → Run) (b : Budget)
    (out : Report) (admitted : ∀ a ∈ axes, a.domain.Nodup ∧ ∀ k, a.known = some k → k ∈ a.domain) :
    let ws := axes.foldl extend [[]]
    (decide (ws.length ≤ min b.worlds 4096) &&
      (costs.all fun c => (b.cap c).all fun n => (spend n (ws.map fun w => (run w).charge c)).isSome) &&
      (ws.all fun w => !ProductControl.over b.buffer (run w).peak) &&
      (ws.all fun w => ProductAnalysis.complete ask (run w).read) &&
      check (problem axes ask run) out) = true ↔
      Affordable b (worlds axes) run ∧
      (∀ w, Legal axes w → ∃ a, (run w).read.Ready a ∧ kind a = ask) ∧
      Correct (problem axes ask run) out := by
  have eq : axes.foldl extend [[]] = worlds axes := by
    rw [enumerate _ _ admitted]
    simp
  simp only [eq, (all_worlds _ _).1]
  exact scenario_iff axes ask run b out

end CoreV4.AP13
