module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHarmonic

@[expose] public section

/-! Genuine L1-based bounds for the actual angular Poisson derivative kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_52ebd77a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angularPoisson_sine_denominator_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2*Real.pi)) :
    2*r*|circleSine (2*Real.pi) 1 θ| *(1-r) ≤ circlePoissonDenominator r θ := by
  let c := circleCosine (2*Real.pi) 1 θ
  let s := circleSine (2*Real.pi) 1 θ
  have hsphere : c^2+s^2 = 1 := circleCosine_sq_add_circleSine_sq θ
  have hsin : s^2 ≤ 2*(1-c) := by nlinarith [sq_nonneg (c-1)]
  have hr : r^2 ≤ r := by nlinarith
  have h0 := mul_le_mul_of_nonneg_right hr (sq_nonneg s)
  have h1 := mul_le_mul_of_nonneg_left hsin hr0
  have hD : circlePoissonDenominator r θ = (1-r)^2+2*r*(1-c) := by
    dsimp [circlePoissonDenominator,c]
    ring
  rw [hD]
  change 2*r*|s| *(1-r) ≤ _
  nlinarith [sq_nonneg ((1-r)-r*|s|),sq_abs s]

theorem abs_circlePoissonAngularKernel_le_poisson {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2*Real.pi)) :
    |circlePoissonAngularKernel r θ| ≤ circlePoissonKernel r θ/(1-r) := by
  have hD := circlePoissonDenominator_pos hr0 hr1 θ
  have hN : 0 ≤ 1-r^2 := by nlinarith
  have hR : 0 < 1-r := by linarith
  have hb := angularPoisson_sine_denominator_bound hr0 hr1 θ
  have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg hN hD.le)
  rw [circlePoissonAngularKernel,abs_div,abs_mul,abs_mul,abs_neg,
    abs_of_nonneg hN,abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr0),
    abs_of_pos (sq_pos_of_pos hD),circlePoissonKernel_rational,div_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hD) (mul_pos hD hR)).mpr
  nlinarith only [hm]

theorem abs_circlePoissonAngularValue_le_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonAngularValue r F θ| ≤ ‖F‖/(1-r) := by
  have hK : Integrable (circlePoissonKernel r) AddCircle.haarAddCircle :=
    (continuous_circlePoissonKernel hr0 hr1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi := norm_integral_le_of_norm_le (μ := AddCircle.haarAddCircle)
    (hK.mul_const (‖F‖/(1-r))) (Filter.Eventually.of_forall fun y =>
      (show ‖circlePoissonAngularKernel r y*F (θ-y)‖ ≤ circlePoissonKernel r y*(‖F‖/(1-r)) from by
        rw [norm_mul,Real.norm_eq_abs]
        exact (mul_le_mul (abs_circlePoissonAngularKernel_le_poisson hr0 hr1 y)
          (F.norm_coe_le_norm (θ-y)) (norm_nonneg _) (by
            exact div_nonneg (circlePoissonKernel_nonneg hr0 hr1 y) (by linarith))).trans_eq (by ring)))
  simpa only [circlePoissonAngularValue,Real.norm_eq_abs,integral_mul_const,
    integral_circlePoissonKernel hr0 hr1,one_mul] using! hi

end Steklov.Realization.Analytic.Holder
