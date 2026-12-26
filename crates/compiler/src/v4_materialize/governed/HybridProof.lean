import DecisionRust
import src.engine.Cost

/-! K23. Repricing a fixed join order, then choosing from any finite list
of quoted plans. This does not assume the planner explores all orders. -/
namespace Cost.Hybrid

theorem counterpenalty : Captured.extraWork 13 5 = 8 := by decide
theorem counterfreed : Captured.dropTable 80 3 = 8 := by decide

theorem reprice (total old fresh : Nat) (h : old ≤ total) (improve : old ≤ fresh) :
    total + Captured.extraWork fresh old = replacedWork total old fresh := by
  unfold Captured.extraWork replacedWork
  omega

theorem bytes (total rows : Nat) :
    Captured.dropTable total rows = releasedBytes total rows := by
  unfold Captured.dropTable releasedBytes hashPayload
  omega

theorem payload (rest rows : Nat) :
    Captured.dropTable (rest + hashPayload rows) rows = rest := by
  rw [bytes]; simp [releasedBytes]

theorem smaller (total rows : Nat) (positive : 0 < rows) (fits : hashPayload rows ≤ total) :
    Captured.dropTable total rows < total := by
  unfold Captured.dropTable
  unfold hashPayload at fits
  omega

def update (limit available : Nat) (best : Option Nat) (p : Nat × Nat) : Option Nat :=
  let fits := Captured.room 0 p.2 available && Captured.room 0 p.1 limit
  if Captured.preferHash best.isSome fits (best.getD 0) p.1 then some p.1 else best

theorem pick (limit available : Nat) (best : Option Nat) (p : Nat × Nat) :
    update limit available best p = cheaper best (offer limit available p) := by
  cases best <;> by_cases w : p.1 ≤ limit <;> by_cases b : p.2 ≤ available <;>
    simp [update, Captured.preferHash, Captured.room, offer, w, b, cheaper]
  split <;> simp only [Option.some.injEq] <;> omega

theorem combine (x y z : Option Nat) :
    cheaper (cheaper x y) z = cheaper x (cheaper y z) := by
  cases x <;> cases y <;> cases z <;> simp [cheaper, Nat.min_assoc]

theorem portfolio (limit available : Nat) (plans : List (Nat × Nat)) (best : Option Nat) :
    plans.foldl (update limit available) best = cheaper best (bestOffer limit available plans) := by
  induction plans generalizing best with
  | nil => cases best <;> rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih, pick, combine]
    rfl

theorem minimum (limit available : Nat) (plans : List (Nat × Nat)) (cap : Nat) :
    (∃ price, plans.foldl (update limit available) none = some price ∧ price ≤ cap) ↔
    ∃ p ∈ plans, p.1 ≤ limit ∧ p.2 ≤ available ∧ p.1 ≤ cap := by
  rw [portfolio, cheaper]
  induction plans with
  | nil => simp [bestOffer]
  | cons p ps ih =>
    rw [show bestOffer limit available (p :: ps) =
        cheaper (offer limit available p) (bestOffer limit available ps) from rfl]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rw [← ih]
    cases h : bestOffer limit available ps <;>
      by_cases fit : p.1 ≤ limit ∧ p.2 ≤ available <;>
      simp [offer, fit, cheaper] <;> omega

end Cost.Hybrid
