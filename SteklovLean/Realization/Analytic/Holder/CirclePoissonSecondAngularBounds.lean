module

public import SteklovLean.Realization.Analytic.Holder.CircleLogPoissonSecondNormBound
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularFarBound

@[expose] public section

/-! Actual second angular Poisson action: boundary-scale and exponentially decaying bounds. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_3167b299_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_circlePoissonSecondAngularValue_log_le {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hr : (1 : ℝ)/2 ≤ Real.exp (-d)) (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonSecondAngularValue (Real.exp (-d)) F θ| ≤ (24/d^2)*‖F‖ := by
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : circlePoissonSecondAngularValue (Real.exp (-d)) F θ = -logarithmicPoissonSecondRadial F d θ := by
    unfold logarithmicPoissonSecondRadial
    linarith [circlePoissonIntegral_polar_equation (Real.exp_pos (-d)) hr1 F θ]
  rw [he,abs_neg]
  exact abs_logarithmicPoissonSecondRadial_le hd hd1 hr F θ

theorem circlePoissonSecondAngularKernel_split {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2*Real.pi)) :
    circlePoissonSecondAngularKernel r θ =
      (-(1-r^2)*(2*r)*circleCosine (2*Real.pi) 1 θ)/(circlePoissonDenominator r θ)^2-
        circlePoissonAngularKernel r θ*(4*r*circleSine (2*Real.pi) 1 θ/circlePoissonDenominator r θ) := by
  unfold circlePoissonSecondAngularKernel circlePoissonAngularKernel
  field_simp [ne_of_gt (circlePoissonDenominator_pos hr0 hr1 θ)]
  ring

theorem abs_circlePoissonSecondAngularKernel_le_small_radius {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/2) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonSecondAngularKernel r θ| ≤ 288*r := by
  have hr : r < 1 := by linarith
  have hD := circlePoissonDenominator_pos hr0 hr θ
  have hden : (1 : ℝ)/4 ≤ circlePoissonDenominator r θ := by
    rw [circlePoissonDenominator_chord]
    nlinarith [mul_nonneg hr0 (sq_nonneg ‖(fourier 1 θ : ℂ)-1‖)]
  have hN : 0 ≤ 1-r^2 := by nlinarith
  have hc := abs_circleCosine_le_one (2*Real.pi) 1 θ
  have hs := abs_circleSine_le_one (2*Real.pi) 1 θ
  have hA : |(-(1-r^2)*(2*r)*circleCosine (2*Real.pi) 1 θ)/(circlePoissonDenominator r θ)^2| ≤ 32*r := by
    rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg hN,
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr0),abs_of_pos (sq_pos_of_pos hD)]
    apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
    have hn := mul_le_mul_of_nonneg_left hc (show 0 ≤ (1-r^2)*(2*r) by positivity)
    have hd2 : (1 : ℝ)/16 ≤ (circlePoissonDenominator r θ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 32*r by positivity),
      mul_nonneg (show 0 ≤ 2*r by positivity) (sq_nonneg r)]
  have hB : |4*r*circleSine (2*Real.pi) 1 θ/circlePoissonDenominator r θ| ≤ 8 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4),abs_of_nonneg hr0,abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hr0]
  rw [circlePoissonSecondAngularKernel_split hr0 hr θ]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hR := mul_le_mul (abs_circlePoissonAngularKernel_le_small_radius hr0 hr1 θ) hB
    (abs_nonneg _) (by positivity : 0 ≤ 32*r)
  linarith

theorem abs_circlePoissonSecondAngularValue_le_small_radius {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/2) (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonSecondAngularValue r F θ| ≤ 288*r*‖F‖ := by
  have hi := norm_integral_le_of_norm_le (μ := AddCircle.haarAddCircle)
    (integrable_const (288*r*‖F‖)) (Filter.Eventually.of_forall fun y =>
      (show ‖circlePoissonSecondAngularKernel r y*F (θ-y)‖ ≤ 288*r*‖F‖ from by
        rw [norm_mul,Real.norm_eq_abs]
        exact mul_le_mul (abs_circlePoissonSecondAngularKernel_le_small_radius hr0 hr1 y)
          (F.norm_coe_le_norm (θ-y)) (norm_nonneg _) (by positivity)))
  have hm : (AddCircle.haarAddCircle : Measure (AddCircle (2*Real.pi))).real Set.univ = 1 := by simp
  simpa only [circlePoissonSecondAngularValue,Real.norm_eq_abs,integral_const,hm,one_smul] using! hi

end Steklov.Realization.Analytic.Holder
