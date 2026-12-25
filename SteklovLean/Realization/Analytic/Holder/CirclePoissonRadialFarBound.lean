module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonKernel
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadial

@[expose] public section

/-! Uniform small-radius bounds for the far radial part of the Poisson source integral. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_3a4185a8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_circlePoissonRadialKernel_le_small_radius {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/2) (θ : AddCircle (2 * Real.pi)) :
    |circlePoissonRadialKernel r θ| ≤ 80 := by
  have hD := circlePoissonDenominator_pos hr0 (show r < 1 by linarith) θ
  have hden : (1 : ℝ)/4 ≤ circlePoissonDenominator r θ := by
    rw [circlePoissonDenominator_chord]
    nlinarith [mul_nonneg hr0 (sq_nonneg ‖(fourier 1 θ : ℂ)-1‖)]
  have hN : |2 * circleCosine (2 * Real.pi) 1 θ * (1+r^2) - 4*r| ≤ 5 := by
    apply (abs_sub (2 * circleCosine (2 * Real.pi) 1 θ * (1+r^2)) (4*r)).trans
    simp only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 4),abs_of_nonneg hr0,
      abs_of_nonneg (show 0 ≤ 1+r^2 by positivity)]
    have hc := mul_le_mul_of_nonneg_right (abs_circleCosine_le_one (2 * Real.pi) 1 θ)
      (show 0 ≤ 1+r^2 by positivity)
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  rw [circlePoissonRadialKernel_simplified,abs_div,abs_of_pos (sq_pos_of_pos hD)]
  apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
  nlinarith [sq_nonneg (circlePoissonDenominator r θ - (1 : ℝ)/4)]

theorem abs_circlePoissonRadialValue_le_small_radius {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ (1 : ℝ)/2)
    (F : C(AddCircle (2 * Real.pi),ℝ)) (θ : AddCircle (2 * Real.pi)) :
    |circlePoissonRadialValue r F θ| ≤ 80 * ‖F‖ := by
  have hi := norm_integral_le_of_norm_le (μ := AddCircle.haarAddCircle)
    (integrable_const (80 * ‖F‖)) (Filter.Eventually.of_forall fun y =>
      (show ‖circlePoissonRadialKernel r y * F (θ-y)‖ ≤ 80 * ‖F‖ from by
        rw [norm_mul,Real.norm_eq_abs]
        exact mul_le_mul (abs_circlePoissonRadialKernel_le_small_radius hr0 hr1 y)
          (F.norm_coe_le_norm (θ-y)) (norm_nonneg _) (by norm_num)))
  have hm : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).real Set.univ = 1 := by simp
  simpa only [circlePoissonRadialValue,Real.norm_eq_abs,integral_const,hm,one_smul] using! hi

end Steklov.Realization.Analytic.Holder
