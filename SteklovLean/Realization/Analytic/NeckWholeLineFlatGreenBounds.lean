module

public import SteklovLean.Realization.Analytic.NeckExponentialTailBounds
public import SteklovLean.Realization.Analytic.NeckWholeLineFlatGreen

@[expose] public section

/-! Explicit frequency-scaled uniform bounds for the actual whole-line inverse. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck

theorem abs_wholeLineFlatGreen_le {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    |wholeLineFlatGreen k q s| ≤ ‖q‖ / k^2 := by
  have h0 := abs_expRightTail_le hk q s
  have h1 := abs_expLeftTail_le hk q s
  unfold wholeLineFlatGreen
  rw [abs_div,abs_neg,abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk)]
  apply (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h0 h1)) (by positivity)).trans_eq
  field_simp
  ring

theorem abs_wholeLineFlatGreenFirst_le {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    |wholeLineFlatGreenFirst k q s| ≤ ‖q‖ / k := by
  unfold wholeLineFlatGreenFirst
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (abs_expLeftTail_le hk q s) (abs_expRightTail_le hk q s))) (by norm_num)).trans_eq (by ring)


end Steklov.Realization.Analytic.Neck
