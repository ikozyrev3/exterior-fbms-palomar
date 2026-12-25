module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialAngularNormBound
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialFarBound

@[expose] public section

/-! Uniform small-radius bounds for the actual mixed derivative kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_c9dbffc0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_circlePoissonRadialAngularKernel_le_small_radius {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/2) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonRadialAngularKernel r θ| ≤ 680 := by
  have hD := circlePoissonDenominator_pos hr0 (show r < 1 by linarith) θ
  have hden : (1 : ℝ)/4 ≤ circlePoissonDenominator r θ := by
    rw [circlePoissonDenominator_chord]
    nlinarith [mul_nonneg hr0 (sq_nonneg ‖(fourier 1 θ : ℂ)-1‖)]
  have hs := abs_circleSine_le_one (2*Real.pi) 1 θ
  have hA : |(-2*circleSine (2*Real.pi) 1 θ*(1+r^2))/(circlePoissonDenominator r θ)^2| ≤ 40 := by
    rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < 1+r^2),abs_of_pos (sq_pos_of_pos hD)]
    apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
    have hn := mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+r^2 by positivity)
    nlinarith [sq_nonneg (circlePoissonDenominator r θ-(1 : ℝ)/4),
      mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hB : |4*r*circleSine (2*Real.pi) 1 θ/circlePoissonDenominator r θ| ≤ 8 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4),abs_of_nonneg hr0,abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hr0]
  unfold circlePoissonRadialAngularKernel
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hR := mul_le_mul (abs_circlePoissonRadialKernel_le_small_radius hr0 hr1 θ) hB (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 80)
  linarith

theorem abs_circlePoissonRadialAngularValue_le_small_radius {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/2) (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonRadialAngularValue r F θ| ≤ 680*‖F‖ := by
  have hi := norm_integral_le_of_norm_le (μ := AddCircle.haarAddCircle)
    (integrable_const (680*‖F‖)) (Filter.Eventually.of_forall fun y =>
      (show ‖circlePoissonRadialAngularKernel r y*F (θ-y)‖ ≤ 680*‖F‖ from by
        rw [norm_mul,Real.norm_eq_abs]
        exact mul_le_mul (abs_circlePoissonRadialAngularKernel_le_small_radius hr0 hr1 y)
          (F.norm_coe_le_norm (θ-y)) (norm_nonneg _) (by norm_num)))
  have hm : (AddCircle.haarAddCircle : Measure (AddCircle (2*Real.pi))).real Set.univ = 1 := by simp
  simpa only [circlePoissonRadialAngularValue,Real.norm_eq_abs,integral_const,hm,one_smul] using! hi

end Steklov.Realization.Analytic.Holder
