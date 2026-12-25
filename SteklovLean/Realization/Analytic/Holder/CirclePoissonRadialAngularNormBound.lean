module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularNormBound
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialAngularKernel
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialBoundaryBound

@[expose] public section

/-! Boundary-scale domination of the genuine radial-angular kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_80bc8c56_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_circlePoissonRadialAngularKernel_le_poisson {r : ℝ}
    (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonRadialAngularKernel r θ| ≤ (12/(1-r)^2)*circlePoissonKernel r θ := by
  have hr : 0 < r := by linarith
  have hδ : 0 < 1-r := sub_pos.mpr hr1
  have hD := circlePoissonDenominator_pos hr.le hr1 θ
  have hS : 2*r*|circleSine (2*Real.pi) 1 θ|/circlePoissonDenominator r θ ≤ 1/(1-r) :=
    (div_le_div_iff₀ hD hδ).mpr (by simpa only [one_mul] using angularPoisson_sine_denominator_bound hr.le hr1 θ)
  have hM : (1+r^2)/r ≤ 4 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith [mul_nonneg hr.le hδ.le]
  have hA : |(-2*circleSine (2*Real.pi) 1 θ*(1+r^2))/(circlePoissonDenominator r θ)^2| ≤
      (4/(1-r)^2)*circlePoissonKernel r θ := by
    rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < 1+r^2),abs_of_pos (sq_pos_of_pos hD)]
    calc
      _ = (2*r*|circleSine (2*Real.pi) 1 θ|/circlePoissonDenominator r θ)*
          ((1+r^2)/r)*(1/circlePoissonDenominator r θ) := by field_simp
      _ ≤ (1/(1-r))*4*(1/circlePoissonDenominator r θ) := by gcongr
      _ = (4/(1-r)^2)*((1-r)/circlePoissonDenominator r θ) := by field_simp
      _ ≤ (4/(1-r)^2)*circlePoissonKernel r θ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [circlePoissonKernel_rational]
        apply div_le_div_of_nonneg_right _ hD.le
        nlinarith [mul_nonneg hr.le hδ.le]
  have hB : |4*r*circleSine (2*Real.pi) 1 θ/circlePoissonDenominator r θ| ≤ 2/(1-r) := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4),abs_of_pos hr,abs_of_pos hD]
    calc
      _ = 2*(2*r*|circleSine (2*Real.pi) 1 θ|/circlePoissonDenominator r θ) := by ring
      _ ≤ 2*(1/(1-r)) := mul_le_mul_of_nonneg_left hS (by norm_num)
      _ = _ := by ring
  unfold circlePoissonRadialAngularKernel
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hR := mul_le_mul (abs_circlePoissonRadialKernel_le_poisson hr0 hr1 θ) hB
    (abs_nonneg _) (mul_nonneg (by positivity) (circlePoissonKernel_nonneg hr.le hr1 θ))
  calc
    _ ≤ (4/(1-r)^2)*circlePoissonKernel r θ+((4/(1-r))*circlePoissonKernel r θ)*(2/(1-r)) := add_le_add hA hR
    _ = _ := by field_simp; ring

def circlePoissonRadialAngularValue (r : ℝ) (F : C(AddCircle (2*Real.pi),ℝ))
    (θ : AddCircle (2*Real.pi)) : ℝ :=
  ∫ y, circlePoissonRadialAngularKernel r y*F (θ-y) ∂AddCircle.haarAddCircle

theorem abs_circlePoissonRadialAngularValue_le_norm {r : ℝ}
    (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1) (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonRadialAngularValue r F θ| ≤ (12/(1-r)^2)*‖F‖ := by
  have hr : 0 ≤ r := by linarith
  have hP := continuous_circlePoissonKernel hr hr1
  have hi := norm_integral_le_of_norm_le
    ((hP.const_mul ((12/(1-r)^2)*‖F‖)).integrable_of_hasCompactSupport
      (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun y => (show ‖circlePoissonRadialAngularKernel r y * F (θ-y)‖ ≤
      ((12/(1-r)^2)*‖F‖)*circlePoissonKernel r y from by
      rw [norm_mul,Real.norm_eq_abs]
      exact (mul_le_mul (abs_circlePoissonRadialAngularKernel_le_poisson hr0 hr1 y)
        (F.norm_coe_le_norm (θ-y)) (norm_nonneg _)
        (mul_nonneg (by positivity) (circlePoissonKernel_nonneg hr hr1 y))).trans_eq (by ring)))
  simpa only [circlePoissonRadialAngularValue,Real.norm_eq_abs,integral_const_mul,
    integral_circlePoissonKernel hr hr1,mul_one] using! hi

end Steklov.Realization.Analytic.Holder
