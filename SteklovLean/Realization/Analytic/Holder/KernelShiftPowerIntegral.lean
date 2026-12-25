module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! The integrated shifted-kernel power has the original Holder exponent for 0 < alpha < 1. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set

theorem mul_integral_shift_power_le {α a b : ℝ} (hα : α < 1) (ha : 0 < a) (hab : a ≤ b) :
    a*(∫ x in a..b, x^(α-2)) ≤ a^α/(1-α) := by
  have hn : (0 : ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun h => not_le_of_gt ha h.1
  rw [integral_rpow (Or.inr ⟨by linarith,hn⟩),show α-2+1=α-1 by ring]
  have he : a*((b^(α-1)-a^(α-1))/(α-1)) =
      (a^α-a*b^(α-1))/(1-α) := by
    rw [Real.rpow_sub ha,Real.rpow_one]
    field_simp [ne_of_gt ha,show α-1 ≠ 0 by linarith,show 1-α ≠ 0 by linarith]
    ring
  rw [he]
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact sub_le_self _ (mul_nonneg ha.le (Real.rpow_nonneg (ha.trans_le hab).le _))

end Steklov.Realization.Analytic.Holder
