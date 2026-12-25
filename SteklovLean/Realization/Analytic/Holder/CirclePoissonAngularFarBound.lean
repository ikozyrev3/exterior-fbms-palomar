module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonKernel
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHarmonic

@[expose] public section

/-! Small-radius decay and joint continuity of the genuine angular derivative kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set
local instance localInstance_b2f876aa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_circlePoissonAngularKernel_le_small_radius {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/2) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonAngularKernel r θ| ≤ 32*r := by
  have hD := circlePoissonDenominator_pos hr0 (show r < 1 by linarith) θ
  have hden : (1 : ℝ)/4 ≤ circlePoissonDenominator r θ := by
    rw [circlePoissonDenominator_chord]
    nlinarith [mul_nonneg hr0 (sq_nonneg ‖(fourier 1 θ : ℂ)-1‖)]
  have hN : 0 ≤ 1-r^2 := by nlinarith
  have hs := abs_circleSine_le_one (2*Real.pi) 1 θ
  have hb : (1-r^2)*|circleSine (2*Real.pi) 1 θ| ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs hN).trans (by nlinarith [sq_nonneg r])
  have hn := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*r by positivity)
  have hd2 : (1 : ℝ)/16 ≤ (circlePoissonDenominator r θ)^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 32*r by positivity)
  rw [circlePoissonAngularKernel,abs_div,abs_mul,abs_mul,abs_neg,
    abs_of_nonneg hN,abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr0),
    abs_of_pos (sq_pos_of_pos hD)]
  apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
  nlinarith only [hn,hm]

theorem abs_circlePoissonAngularValue_le_small_radius {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/2) (F : C(AddCircle (2*Real.pi),ℝ))
    (θ : AddCircle (2*Real.pi)) : |circlePoissonAngularValue r F θ| ≤ 32*r*‖F‖ := by
  have hi := norm_integral_le_of_norm_le (μ := AddCircle.haarAddCircle)
    (integrable_const (32*r*‖F‖)) (Filter.Eventually.of_forall fun y =>
      (show ‖circlePoissonAngularKernel r y*F (θ-y)‖ ≤ 32*r*‖F‖ from by
        rw [norm_mul,Real.norm_eq_abs]
        exact mul_le_mul (abs_circlePoissonAngularKernel_le_small_radius hr0 hr1 y)
          (F.norm_coe_le_norm (θ-y)) (norm_nonneg _) (by positivity)))
  have hm : (AddCircle.haarAddCircle : Measure (AddCircle (2*Real.pi))).real univ = 1 := by simp
  simpa only [circlePoissonAngularValue,Real.norm_eq_abs,integral_const,hm,one_smul] using! hi

theorem continuousOn_circlePoissonAngularKernel_joint :
    ContinuousOn (fun p : ℝ × AddCircle (2*Real.pi) => circlePoissonAngularKernel p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  apply ContinuousOn.div
    (show ContinuousOn (fun p : ℝ × AddCircle (2*Real.pi) =>
      -(1-p.1^2)*(2*p.1)*circleSine (2*Real.pi) 1 p.2) _ by
      exact (((continuous_const.sub (continuous_fst.pow 2)).neg.mul
        (continuous_const.mul continuous_fst)).mul ((continuous_circleSine _ _).comp continuous_snd)).continuousOn)
    (continuous_circlePoissonDenominator.pow 2).continuousOn
  intro p hp
  exact pow_ne_zero 2 (ne_of_gt (circlePoissonDenominator_pos hp.1.1.le hp.1.2 p.2))

end Steklov.Realization.Analytic.Holder
