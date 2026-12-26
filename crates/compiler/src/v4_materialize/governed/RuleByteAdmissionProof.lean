import DecisionRust
import src.engine.Cost
import crates.compiler.src.v4_materialize.governed.GovernorProof

/-! K40. When quoted plans are exhausted, rule binding can start in a
whole-word lease if its scratch and work quote fit. K16 still governs
each allocation and charge. A rejected append cannot publish a head. -/
namespace Cost.RuleByteAdmission

theorem counterrulebytes :
    Captured.tryRuleBind true 24 24 318 318 = true ∧
    Captured.tryRuleBind true 24 23 318 318 = false ∧
    Captured.tryRuleBind true 24 24 318 317 = false := by decide

theorem boundary (rules : Bool) (scratch available quote cap : Nat) :
    Captured.tryRuleBind rules scratch available quote cap =
      mayTryRuleBind rules scratch available quote cap := by
  have fits : scratch ≤ Captured.wholeWordBytes available ↔
      (scratch + 3) / 4 ≤ available / 4 := by
    simp only [Captured.wholeWordBytes]
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [Captured.tryRuleBind, mayTryRuleBind, Bool.and_eq_true, decide_eq_true_eq, fits]
  exact ⟨fun ⟨⟨⟨rule, space⟩, cost⟩, live⟩ => ⟨rule, live, cost, space⟩,
    fun ⟨rule, live, cost, space⟩ => ⟨⟨⟨rule, space⟩, cost⟩, live⟩⟩

theorem lease_fits (rules : Bool) (scratch available quote cap : Nat)
    (allowed : Captured.tryRuleBind rules scratch available quote cap) :
    rules = true ∧ scratch ≤ Captured.wholeWordBytes available ∧
      Captured.wholeWordBytes available ≤ available ∧ quote ≤ cap ∧ 0 < cap := by
  simp only [Captured.tryRuleBind, Bool.and_eq_true, decide_eq_true_eq] at allowed
  refine ⟨allowed.1.1.1, allowed.1.1.2, ?_, allowed.1.2, allowed.2⟩
  simp only [Captured.wholeWordBytes]
  omega

theorem append_fits (used available : Nat) :
    Captured.room used 20 (Captured.wholeWordBytes available) ↔
      (used + 23) / 4 ≤ available / 4 := by
  rw [Governor.boundary]
  simp only [Captured.wholeWordBytes]
  omega

end Cost.RuleByteAdmission
