import DecisionRust
import src.engine.Cost
import crates.pack.src.v4.matching_kernel.SearchCostProof
import crates.pack.src.v4.SpaceCostProof
import crates.compiler.src.v4.BuildCostProof
import crates.reasoner.src.v4.MeterCostProof
import crates.reasoner.src.v4.SortCostProof
import crates.reasoner.src.v4.StageCostProof

/-! Controlled requests sharing immutable Pack columns. Trace inputs describe
actual access intervals, sorts and reservations. This does not derive a
query plan from SPARQL, certify Drop, or bound other heap allocations. -/
namespace Cost.Request

def applyChecked (cap : Nat) (s : Ledger) : Event → Ledger
  | .release n =>
    if Captured.badRelease s.live n then { s with stopped := true }
    else Meter.applyEvent cap s (.release n)
  | e => Meter.applyEvent cap s e

def finish (s : Ledger) (answer : Option Nat) :=
  Captured.deliver (s.stopped || Captured.outstanding s.live) answer

theorem counterreturn : (applyChecked 1 ⟨1,1,false⟩ (.release 1)).live = 0 := by decide
theorem counterdebt : finish ⟨1,1,false⟩ (some 1) = none := by decide

/-- Even a malformed return keeps the balance intact and latches failure. -/
theorem checked (cap : Nat) (fits : cap < 2^64) (s : Ledger) (h : Valid cap s) (e : Event) :
    let t := applyChecked cap s e
    t = guarded cap s e ∧ Valid cap t ∧ s.peak ≤ t.peak ∧
      (s.stopped → t.stopped ∧ t.live ≤ s.live) ∧
      (step cap s e = none → t.stopped ∧ t.live = s.live) := by
  cases he : step cap s e with
  | none =>
    cases e with
    | retain => simp [step] at he; split at he <;> contradiction
    | stop => simp [step] at he
    | release n =>
      simp [step] at he
      simp [guarded, step, applyChecked, Captured.badRelease, he, Nat.not_le.mpr he, Valid] at *
      exact h
  | some u =>
    have eq : applyChecked cap s e = Meter.applyEvent cap s e := by
      cases e with
      | release n =>
        have safe : n ≤ s.live := by simp [step] at he; exact he.1
        simp [applyChecked, Captured.badRelease, Nat.not_lt.mpr safe]
      | _ => rfl
    obtain ⟨same,valid,peak,st⟩ := Meter.event fits h he
    simp only [eq, same, guarded, he, Option.getD_some]
    exact ⟨trivial,valid,peak,st,by simp⟩

theorem all_events (cap : Nat) (fits : cap < 2^64) (s : Ledger) (h : Valid cap s)
    (events : List Event) :
    let t := events.foldl (applyChecked cap) s
    t = events.foldl (guarded cap) s ∧ Valid cap t ∧
      (s.stopped → t.stopped ∧ t.live ≤ s.live) := by
  induction events generalizing s with
  | nil => simp [h]
  | cons e es ih =>
    obtain ⟨eq,v,_,st,_⟩ := checked cap fits s h e
    obtain ⟨eq',v',st'⟩ := ih _ v
    simp only [List.foldl_cons, ← eq]
    refine ⟨eq',v',fun hs => ?_⟩
    obtain ⟨a,b⟩ := st hs
    exact ⟨(st' a).1, Nat.le_trans (st' a).2 b⟩

theorem delivery (cap : Nat) (fits : cap < 2^64) (events : List Event) (answer : Option Nat) :
    let t := events.foldl (applyChecked cap) empty
    t.peak ≤ cap ∧ finish t answer =
      if publishable (events.foldl (guarded cap) empty) then answer else none := by
  obtain ⟨eq,h,_⟩ := all_events cap fits empty (by simp [Valid, empty]) events
  refine ⟨h.2, ?_⟩
  rw [← eq]
  simp [finish, Captured.deliver, Captured.outstanding, publishable]
  grind

/-- Compare every observed sort prefix with its size-only bound. -/
theorem sort_sum (jobs : List (Nat × Nat))
    (ok : ∀ j ∈ jobs, ∃ fast, Sort.Trace j.1 fast j.2) :
    (jobs.map Prod.snd).sum ≤ ((jobs.map Prod.fst).map (fun n => comparisons n false)).sum := by
  induction jobs with
  | nil => simp
  | cons j rest ih =>
    obtain ⟨_,tr⟩ := ok j (by simp)
    exact Nat.add_le_add (Sort.bound tr).2 (ih fun x hx => ok x (by simp [hx]))

/-- K1 and K11 work units stay separate. The K12 counter cannot exceed the
comparison bound or the cap even if the final comparison was denied.
For a denied event use the trace up to and including that attempted charge. -/
theorem work (q : Nat) (ranges : List (Nat × Nat × Nat)) (jobs : List (Nat × Nat))
    (hits : ∀ r ∈ ranges, r.2.1 ≤ q ∧ Search.Visits r.2.1 r.1 r.2.2)
    (ok : ∀ j ∈ jobs, ∃ fast, Sort.Trace j.1 fast j.2)
    (limit : Option Nat) (fits : ceiling limit < 2^64) :
    let budget := requestWork q (ranges.map fun r => r.2.1 - r.1) (jobs.map Prod.fst)
    ∃ costs, (ranges.mapM fun r => Search.execute true q r.2.2) = some costs ∧
      costs.sum ≤ budget.1 ∧ (jobs.map Prod.snd).sum ≤ budget.2 ∧
      (Stage.meter limit (jobs.map Prod.snd).sum).1 ≤ min budget.2 (ceiling limit) := by
  obtain ⟨costs,eq,bound⟩ := Search.repeated q ranges hits
  have counts := sort_sum jobs ok
  refine ⟨costs,eq,?_,counts,?_⟩
  · simpa [requestWork] using bound
  · rw [Stage.exact _ fits]
    simp only [charged, requestWork]
    omega

def paged (row word n : Nat) :=
  Space.logicalSlots n * row + (Space.logicalSlots n + Space.logicalSlots n) * word

theorem reader (row word : Nat) (sizes : List Nat) :
    (sizes.map (paged row word)).sum ≤ readerBytes row word sizes ∧
    readerBytes row word sizes ≤ (sizes.sum + 511*sizes.length) * (row + 2*word) := by
  induction sizes with
  | nil => simp [readerBytes]
  | cons n ns ih =>
    have b := Space.sort_bound n n n row word (by omega) (by omega)
    simp only [readerBytes, List.map_cons, List.sum_cons, List.length_cons] at *
    constructor
    · exact Nat.add_le_add b.1 ih.1
    · rw [show n + ns.sum + 511 * (ns.length + 1) =
          n + 511 + (ns.sum + 511 * ns.length) by omega, Nat.add_mul]
      exact Nat.add_le_add b.2 ih.2

/-- Each sort entry must own a distinct reservation. A snapshot of several
simultaneously live sorts needs a rounding allowance for *each* sort. -/
theorem reserved (cap : Nat) (fits : cap < 2^64) (events : List Event)
    (row word : Nat) (sizes : List Nat)
    (held : sizes.sum ≤ (events.foldl (applyChecked cap) empty).live) :
    (sizes.map (paged row word)).sum ≤ (cap + 511*sizes.length) * (row + 2*word) := by
  obtain ⟨_,v,_⟩ := all_events cap fits empty (by simp [Valid, empty]) events
  have count := Nat.le_trans held (Nat.le_trans v.1 v.2)
  obtain ⟨a,b⟩ := reader row word sizes
  exact Nat.le_trans (Nat.le_trans a b) (Nat.mul_le_mul_right _ (by omega))

/-- Shared columns once, private workspaces added for concurrent readers.
This is a snapshot upper bound, not the sum of non-overlapping phases. -/
theorem resident (q refs row word : Nat) (readers : List (List Nat)) :
    16*q + 8*(q+1) + 4*refs + (q+7)/8 + 3*(4*q) +
      (readers.map fun ns => (ns.map (paged row word)).sum).sum ≤
    residentBytes q refs row word readers := by
  rw [Build.indexed]
  unfold residentBytes
  apply Nat.add_le_add_left
  induction readers with
  | nil => simp
  | cons ns rest ih => exact Nat.add_le_add (reader row word ns).1 ih

end Cost.Request
