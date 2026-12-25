module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialBoundaryBound
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSecondRadial

@[expose] public section

/-! Boundary-scale L1 control of the genuine second radial kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_a5073cfc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circlePoissonSecondRadialKernel_split {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2*Real.pi)) :
    circlePoissonSecondRadialKernel r θ =
      4*(r*circleCosine (2*Real.pi) 1 θ-1)/(circlePoissonDenominator r θ)^2-
        circlePoissonRadialKernel r θ * (4*(r-circleCosine (2*Real.pi) 1 θ)/circlePoissonDenominator r θ) := by
  rw [circlePoissonRadialKernel_simplified]
  unfold circlePoissonSecondRadialKernel
  field_simp [ne_of_gt (circlePoissonDenominator_pos hr0 hr1 θ)]
  ring

theorem abs_circlePoissonSecondRadialKernel_le_poisson {r : ℝ}
    (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonSecondRadialKernel r θ| ≤ (20/(1-r)^2)*circlePoissonKernel r θ := by
  have hr : 0 ≤ r := by linarith
  have hδ : 0 < 1-r := sub_pos.mpr hr1
  have hD := circlePoissonDenominator_pos hr hr1 θ
  have hc := (abs_le.mp (abs_circleCosine_le_one (2*Real.pi) 1 θ)).2
  have hrc : r*circleCosine (2*Real.pi) 1 θ ≤ 1 := by
    nlinarith [mul_nonneg hr (show 0 ≤ 1-circleCosine (2*Real.pi) 1 θ by linarith)]
  have hN : (1-r*circleCosine (2*Real.pi) 1 θ)*(1-r) ≤ circlePoissonDenominator r θ := by
    unfold circlePoissonDenominator
    nlinarith [mul_nonneg (show 0 ≤ r*(1+r) by positivity)
      (show 0 ≤ 1-circleCosine (2*Real.pi) 1 θ by linarith)]
  have hN' : 1-r*circleCosine (2*Real.pi) 1 θ ≤ circlePoissonDenominator r θ/(1-r) :=
    (le_div_iff₀ hδ).mpr hN
  have hA : |4*(r*circleCosine (2*Real.pi) 1 θ-1)/(circlePoissonDenominator r θ)^2| ≤
      (4/(1-r)^2)*circlePoissonKernel r θ := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonpos (sub_nonpos.mpr hrc),abs_of_pos (sq_pos_of_pos hD)]
    calc
      _ = 4*(1-r*circleCosine (2*Real.pi) 1 θ)/(circlePoissonDenominator r θ)^2 := by ring
      _ ≤ 4*(circlePoissonDenominator r θ/(1-r))/(circlePoissonDenominator r θ)^2 := by gcongr
      _ = (4/(1-r)^2)*((1-r)/circlePoissonDenominator r θ) := by field_simp
      _ ≤ (4/(1-r)^2)*circlePoissonKernel r θ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [circlePoissonKernel_rational]
        apply div_le_div_of_nonneg_right _ hD.le
        nlinarith [mul_nonneg hr hδ.le]
  have hB : |4*(r-circleCosine (2*Real.pi) 1 θ)/circlePoissonDenominator r θ| ≤ 4/(1-r) := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4),abs_of_pos hD]
    have hb := abs_radius_sub_circleCosine_mul_boundary_le hr0 hr1 θ
    have h : |r-circleCosine (2*Real.pi) 1 θ|/circlePoissonDenominator r θ ≤ 1/(1-r) :=
      (div_le_div_iff₀ hD hδ).mpr (by simpa only [one_mul] using hb)
    calc
      _ = 4*(|r-circleCosine (2*Real.pi) 1 θ|/circlePoissonDenominator r θ) := by ring
      _ ≤ 4*(1/(1-r)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by ring
  rw [circlePoissonSecondRadialKernel_split hr hr1 θ]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hb := mul_le_mul (abs_circlePoissonRadialKernel_le_poisson hr0 hr1 θ) hB
    (abs_nonneg _) (mul_nonneg (by positivity) (circlePoissonKernel_nonneg hr hr1 θ))
  exact (add_le_add hA hb).trans_eq (by field_simp; ring)


theorem abs_circlePoissonSecondRadialValue_le_norm {r : ℝ}
    (hr0 : (1 : ℝ)/2 ≤ r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |circlePoissonSecondRadialValue r F θ| ≤ (20/(1-r)^2)*‖F‖ := by
  have hr : 0 ≤ r := by linarith
  have hP := continuous_circlePoissonKernel hr hr1
  have hi := norm_integral_le_of_norm_le
    ((hP.const_mul ((20/(1-r)^2)*‖F‖)).integrable_of_hasCompactSupport
      (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun y => (show ‖circlePoissonSecondRadialKernel r y * F (θ-y)‖ ≤
      ((20/(1-r)^2)*‖F‖)*circlePoissonKernel r y from by
      rw [norm_mul,Real.norm_eq_abs]
      have h := mul_le_mul (abs_circlePoissonSecondRadialKernel_le_poisson hr0 hr1 y)
        (F.norm_coe_le_norm (θ-y)) (norm_nonneg _)
        (mul_nonneg (by positivity) (circlePoissonKernel_nonneg hr hr1 y))
      exact h.trans_eq (by ring)))
  simpa only [circlePoissonSecondRadialValue,Real.norm_eq_abs,integral_const_mul,
    integral_circlePoissonKernel hr hr1,mul_one] using! hi

end Steklov.Realization.Analytic.Holder
