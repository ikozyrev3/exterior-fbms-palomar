module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadial
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialBoundaryBound

@[expose] public section

/-! Actual L1 and sup-norm estimates of differentiated Poisson averaging. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_a98d3c84_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem abs_circlePoissonRadialValue_le_norm {r : ℝ}
    (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1)
    (F : C(AddCircle (2 * Real.pi),ℝ)) (θ : AddCircle (2 * Real.pi)) :
    |circlePoissonRadialValue r F θ| ≤ (4/(1-r)) * ‖F‖ := by
  have hP := continuous_circlePoissonKernel (show 0 ≤ r by linarith) hr1
  have hi := norm_integral_le_of_norm_le
    ((hP.const_mul ((4/(1-r))*‖F‖)).integrable_of_hasCompactSupport
      (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun y => (show ‖circlePoissonRadialKernel r y * F (θ-y)‖ ≤
      ((4/(1-r))*‖F‖) * circlePoissonKernel r y from by
      rw [norm_mul,Real.norm_eq_abs]
      have h := mul_le_mul (abs_circlePoissonRadialKernel_le_poisson hr0 hr1 y)
        (F.norm_coe_le_norm (θ-y)) (norm_nonneg _) (by positivity [circlePoissonKernel_nonneg (show 0 ≤ r by linarith) hr1 y])
      exact h.trans_eq (by ring)))
  change |circlePoissonRadialValue r F θ| ≤ _
  simpa only [circlePoissonRadialValue,Real.norm_eq_abs,integral_const_mul,
    integral_circlePoissonKernel (show 0 ≤ r by linarith) hr1,mul_one] using hi

theorem exp_neg_div_one_sub_exp_neg_le_inv {d : ℝ} (hd : 0 < d) :
    Real.exp (-d) / (1-Real.exp (-d)) ≤ 1/d := by
  have hδ : 0 < 1-Real.exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (div_le_div_iff₀ hδ hd).mpr
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (Real.exp_pos (-d)).le
  rw [← Real.exp_add] at h
  simp only [neg_add_cancel,Real.exp_zero] at h
  nlinarith only [h]

end Steklov.Realization.Analytic.Holder
