module

public import SteklovLean.Realization.Analytic.Holder.CircleLogPoissonRadialAngle
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialAngularFarBound

@[expose] public section

/-! Actual angular shifts of the radial Poisson average in the exponentially decaying regime. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_0197d701_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_exp_circlePoissonRadialValue_angle_sub_far_le {d a b : ℝ} (hd : 0 < d)
    (hr : Real.exp (-d) ≤ (1 : ℝ)/2) (hab : a ≤ b) (F : C(AddCircle (2*Real.pi),ℝ)) :
    |Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F (b : AddCircle (2*Real.pi))-
      Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F (a : AddCircle (2*Real.pi))| ≤
      (680*Real.exp (-d)*‖F‖)*(b-a) := by
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hf (x : ℝ) (_hx : x ∈ Icc a b) :=
    ((hasDerivAt_circlePoissonRadialValue_angle_kernel (Real.exp_pos _) hr1 F x).const_mul (Real.exp (-d))).hasDerivWithinAt (s := Icc a b)
  have hb (x : ℝ) (_hx : x ∈ Ico a b) :
      ‖Real.exp (-d)*circlePoissonRadialAngularValue (Real.exp (-d)) F (x : AddCircle (2*Real.pi))‖ ≤
        680*Real.exp (-d)*‖F‖ := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left
      (abs_circlePoissonRadialAngularValue_le_small_radius (Real.exp_pos _).le hr F (x : AddCircle (2*Real.pi)))
      (Real.exp_pos _).le).trans_eq (by ring)
  simpa only [Real.norm_eq_abs] using!
    norm_image_sub_le_of_norm_deriv_le_segment' hf hb b (right_mem_Icc.mpr hab)

end Steklov.Realization.Analytic.Holder
