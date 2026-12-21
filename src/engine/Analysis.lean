import src.engine.Control
import src.scenario.Inputs
import src.diff

/-! Admission of a whole analysis at the SDK boundary. Query answers are
independent reference answers. Inputs have already passed RDF, program,
version and domain validation. Costs are observed by the caller of the
model. Neither a scheduler nor an external SPARQL evaluator is assumed
to produce correct measurements or answers by definition. -/
namespace ProductAnalysis
open ProductControl

structure Read (α : Type) where
  raw : Option (Answer α)
  limits : Limits := {}
  trace : List Demand := []

variable {α : Type}

def Read.result (r : Read α) := forAnalysis (publish r.limits r.trace r.raw)

def Read.Ready (r : Read α) (a : Answer α) : Prop :=
  r.raw = some a ∧ Allowed r.limits r.trace ∧ Fits r.limits a

theorem ready_iff (r : Read α) (a : Answer α) :
    r.result = some a ↔ r.Ready a := analysis_iff _ _ _ _

def selectRows (r : Read α) :=
  match r.result with
  | some (.select xs) => some xs
  | _ => none

theorem rows_iff (r : Read α) (xs : List α) :
    selectRows r = some xs ↔ r.Ready (.select xs) := by
  rw [← ready_iff]
  unfold selectRows
  cases r.result with
  | none => simp
  | some answer => cases answer <;> simp

/-- A valid delta cannot be obtained from a partial prefix of either side,
even if its counts happen to match both prefixes perfectly. -/
theorem compare_iff [DecidableEq α] (a b : Read α) (limit : Nat) (d : ProductDiff.Delta α) :
    ProductDiff.accept (selectRows a) (selectRows b) limit d = true ↔
      ∃ xs ys, a.Ready (.select xs) ∧ b.Ready (.select ys) ∧ ProductDiff.Correct xs ys limit d := by
  simp only [ProductDiff.complete_iff, rows_iff]

/-- Serial runs consume a common allowance. The next run can spend only
what the earlier runs left. Buffer occupancy is handled separately. -/
def fund : List Nat → Nat → Bool
  | [], _ => true
  | n :: rest, left => decide (n ≤ left) && fund rest (left - n)

theorem fund_iff (charges : List Nat) (cap : Nat) :
    fund charges cap = true ↔ charges.sum ≤ cap := by
  induction charges generalizing cap with
  | nil => simp [fund]
  | cons n ns ih =>
    simp only [fund, Bool.and_eq_true, decide_eq_true_eq, ih, List.sum_cons]
    omega

open Scenario

inductive Cost where
  | rows | scan | plan | join | path | sort | facts | intermediate
  deriving DecidableEq

def costs : List Cost := [.rows, .scan, .plan, .join, .path, .sort, .facts, .intermediate]

structure Budget where
  worlds : Nat
  cap : Cost → Option Nat := fun _ => none
  buffer : Option Nat := none

structure Run where
  read : Read Row
  charge : Cost → Nat
  peak : Nat

def within (b : Budget) (ws : List World) (run : World → Run) :=
  decide (ws.length ≤ min b.worlds 4096) &&
    (costs.all fun c => (b.cap c).all (fund (ws.map fun w => (run w).charge c))) &&
    ws.all fun w => !over b.buffer (run w).peak

def Affordable (b : Budget) (ws : List World) (run : World → Run) : Prop :=
  ws.length ≤ b.worlds ∧ ws.length ≤ 4096 ∧
  (∀ c n, b.cap c = some n → (ws.map fun w => (run w).charge c).sum ≤ n) ∧
  ∀ w ∈ ws, ∀ n, b.buffer = some n → (run w).peak ≤ n

theorem within_iff (b : Budget) (ws : List World) (run : World → Run) :
    within b ws run = true ↔ Affordable b ws run := by
  have all (c : Cost) : c ∈ costs := by cases c <;> decide
  have charge (c : Cost) :
      (b.cap c).all (fund (ws.map fun w => (run w).charge c)) = true ↔
        ∀ n, b.cap c = some n → (ws.map fun w => (run w).charge c).sum ≤ n := by
    cases b.cap c <;> simp [fund_iff]
  simp only [within, Bool.and_eq_true, decide_eq_true_eq, Nat.le_min, List.all_eq_true,
    all, true_implies, charge, Bool.not_eq_true', over_iff, Affordable, and_assoc]

def kind : Answer Row → Bool
  | .ask _ => true
  | .select _ => false

def bag : Option (Answer Row) → List Row
  | some (.select xs) => xs
  | some (.ask true) => ["true"]
  | _ => []

def complete (ask : Bool) (r : Read Row) := r.result.any fun a => kind a == ask

theorem complete_iff (ask : Bool) (r : Read Row) :
    complete ask r = true ↔ ∃ a, r.Ready a ∧ kind a = ask := by
  simp only [complete, ← ready_iff]
  cases r.result <;> simp

def problem (axes : List Axis) (ask : Bool) (run : World → Run) : Problem :=
  ⟨axes, fun w => bag (run w).read.raw, ask⟩

def scenario (axes : List Axis) (ask : Bool) (run : World → Run) (b : Budget)
    (out : Report) : Bool :=
  let ws := worlds axes
  within b ws run && (ws.all fun w => complete ask (run w).read) &&
    check (problem axes ask run) out

/-- This gate rules out substituting an empty answer for a failed world.
It checks every legal completion, even those omitted by the producer. -/
theorem scenario_iff (axes : List Axis) (ask : Bool) (run : World → Run) (b : Budget)
    (out : Report) :
    scenario axes ask run b out = true ↔
      Affordable b (worlds axes) run ∧
      (∀ w, Legal axes w → ∃ a, (run w).read.Ready a ∧ kind a = ask) ∧
      Correct (problem axes ask run) out := by
  simp only [scenario, Bool.and_eq_true, within_iff, List.all_eq_true, worlds_exact,
    complete_iff, check_iff, and_assoc]

theorem refused (axes : List Axis) (ask : Bool) (run : World → Run) (b : Budget)
    (w : World) (legal : Legal axes w) (missing : (run w).read.result = none) (out : Report) :
    scenario axes ask run b out = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨a, ready, _⟩ := ((scenario_iff _ _ _ _ _).mp ok).2.1 w legal
  rw [(ready_iff _ _).mpr ready] at missing
  contradiction

theorem determines {axes : List Axis} {ask : Bool} {run : World → Run} {b : Budget}
    {out : Report} (ok : scenario axes ask run b out = true) :
    ∀ keys, Determines out keys ↔ ∀ k ∈ out.affects, k ∈ keys :=
  least_inputs ((scenario_iff _ _ _ _ _).mp ok).2.2

end ProductAnalysis
