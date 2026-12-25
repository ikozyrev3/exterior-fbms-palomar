module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialAngularNormBound
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialNormBound

@[expose] public section

/-! Actual angular differentiation of radial Poisson averaging, with no derivatives of the profile. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_4665547d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem hasDerivAt_circlePoissonRadialValue_angle_kernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => circlePoissonRadialValue r F (x : AddCircle (2*Real.pi)))
      (circlePoissonRadialAngularValue r F (θ : AddCircle (2*Real.pi))) θ := by
  have hR : Continuous (circlePoissonRadialKernel r) :=
    continuousOn_circlePoissonRadialKernel_joint.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hr0,hr1⟩,mem_univ y⟩)
  exact hasDerivAt_circleKernelConvolution_kernel
    ⟨circlePoissonRadialKernel r,hR⟩
    ⟨circlePoissonRadialAngularKernel r,continuous_circlePoissonRadialAngularKernel hr0 hr1⟩ F
    (hasDerivAt_circlePoissonRadialKernel_angle hr0.le hr1) θ

theorem abs_exp_circlePoissonRadialAngularValue_le {d : ℝ} (hd : 0 < d)
    (hr : (1 : ℝ)/2 ≤ Real.exp (-d)) (F : C(AddCircle (2*Real.pi),ℝ)) (θ : AddCircle (2*Real.pi)) :
    |Real.exp (-d)*circlePoissonRadialAngularValue (Real.exp (-d)) F θ| ≤ (24/d^2)*‖F‖ := by
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hδ : 0 < 1-Real.exp (-d) := sub_pos.mpr hr1
  have hratio := exp_neg_div_one_sub_exp_neg_le_inv hd
  have hinv : 1/Real.exp (-d) ≤ (2 : ℝ) := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-d)*((12/(1-Real.exp (-d))^2)*‖F‖) :=
      mul_le_mul_of_nonneg_left (abs_circlePoissonRadialAngularValue_le_norm hr hr1 F θ) (Real.exp_pos _).le
    _ = 12*(Real.exp (-d)/(1-Real.exp (-d)))^2*(1/Real.exp (-d))*‖F‖ := by
      field_simp
    _ ≤ 12*(1/d)^2*2*‖F‖ := by gcongr
    _ = _ := by simp only [div_pow]; ring

theorem abs_exp_circlePoissonRadialValue_angle_sub_near_le {d a b : ℝ} (hd : 0 < d)
    (hr : (1 : ℝ)/2 ≤ Real.exp (-d)) (hab : a ≤ b) (F : C(AddCircle (2*Real.pi),ℝ)) :
    |Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F (b : AddCircle (2*Real.pi))-
      Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d)) F (a : AddCircle (2*Real.pi))| ≤
      ((24/d^2)*‖F‖)*(b-a) := by
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hf (x : ℝ) (hx : x ∈ Icc a b) :=
    ((hasDerivAt_circlePoissonRadialValue_angle_kernel (Real.exp_pos _) hr1 F x).const_mul (Real.exp (-d))).hasDerivWithinAt (s := Icc a b)
  have hb (x : ℝ) (_hx : x ∈ Ico a b) :
      ‖Real.exp (-d)*circlePoissonRadialAngularValue (Real.exp (-d)) F (x : AddCircle (2*Real.pi))‖ ≤ (24/d^2)*‖F‖ := by
    simpa only [Real.norm_eq_abs] using abs_exp_circlePoissonRadialAngularValue_le hd hr F (x : AddCircle (2*Real.pi))
  simpa only [Real.norm_eq_abs] using!
    norm_image_sub_le_of_norm_deriv_le_segment' hf hb b (right_mem_Icc.mpr hab)

end Steklov.Realization.Analytic.Holder
