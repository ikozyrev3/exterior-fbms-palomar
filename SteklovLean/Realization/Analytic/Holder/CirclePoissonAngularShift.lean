module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSecondAngularBounds

@[expose] public section

/-! Actual angular shifts of the differentiated Poisson average for arbitrary continuous profiles. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_0e1f7ed8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_circlePoissonAngularValue_log_angle_sub_near_le {d a b : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hr : (1 : ℝ)/2 ≤ Real.exp (-d)) (hab : a ≤ b)
    (F : C(AddCircle (2*Real.pi),ℝ)) :
    |circlePoissonAngularValue (Real.exp (-d)) F (b : AddCircle (2*Real.pi))-
      circlePoissonAngularValue (Real.exp (-d)) F (a : AddCircle (2*Real.pi))| ≤ ((24/d^2)*‖F‖)*(b-a) := by
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hf (x : ℝ) (_hx : x ∈ Icc a b) :=
    (hasDerivAt_circlePoissonAngularValue (Real.exp_pos _).le hr1 F x).hasDerivWithinAt (s := Icc a b)
  have hb (x : ℝ) (_hx : x ∈ Ico a b) :
      ‖circlePoissonSecondAngularValue (Real.exp (-d)) F (x : AddCircle (2*Real.pi))‖ ≤ (24/d^2)*‖F‖ := by
    simpa only [Real.norm_eq_abs] using abs_circlePoissonSecondAngularValue_log_le hd hd1 hr F (x : AddCircle (2*Real.pi))
  simpa only [Real.norm_eq_abs] using! norm_image_sub_le_of_norm_deriv_le_segment' hf hb b (right_mem_Icc.mpr hab)

theorem abs_circlePoissonAngularValue_log_angle_sub_far_le {d a b : ℝ}
    (hd : 0 < d) (hr : Real.exp (-d) ≤ (1 : ℝ)/2) (hab : a ≤ b)
    (F : C(AddCircle (2*Real.pi),ℝ)) :
    |circlePoissonAngularValue (Real.exp (-d)) F (b : AddCircle (2*Real.pi))-
      circlePoissonAngularValue (Real.exp (-d)) F (a : AddCircle (2*Real.pi))| ≤ (288*Real.exp (-d)*‖F‖)*(b-a) := by
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hf (x : ℝ) (_hx : x ∈ Icc a b) :=
    (hasDerivAt_circlePoissonAngularValue (Real.exp_pos _).le hr1 F x).hasDerivWithinAt (s := Icc a b)
  have hb (x : ℝ) (_hx : x ∈ Ico a b) :
      ‖circlePoissonSecondAngularValue (Real.exp (-d)) F (x : AddCircle (2*Real.pi))‖ ≤ 288*Real.exp (-d)*‖F‖ := by
    simpa only [Real.norm_eq_abs] using abs_circlePoissonSecondAngularValue_le_small_radius (Real.exp_pos _).le hr F (x : AddCircle (2*Real.pi))
  simpa only [Real.norm_eq_abs] using! norm_image_sub_le_of_norm_deriv_le_segment' hf hb b (right_mem_Icc.mpr hab)

end Steklov.Realization.Analytic.Holder
