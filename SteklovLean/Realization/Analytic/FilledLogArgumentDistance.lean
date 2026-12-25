module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.IsLocallyClosed

@[expose] public section

/-! Quantitative comparison of the direct logarithmic argument with
radial and shortest-angle coordinate separation. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem radial_chord_lower {r : ℝ} (hr : 0≤r) (z : ℂ) (hz : ‖z‖=1) :
    1-r≤‖1-(r : ℂ)*z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((r : ℂ)*z)
  simpa only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,hz,mul_one] using h

theorem unit_chord_le_twice_radial_chord {r : ℝ} (hr : 0≤r) (hr1 : r≤1)
    (z : ℂ) (hz : ‖z‖=1) :
    ‖1-z‖≤2*‖1-(r : ℂ)*z‖ := by
  have h := norm_add_le (1-(r : ℂ)*z) (((r : ℂ)-1)*z)
  have he : 1-(r : ℂ)*z+((r : ℂ)-1)*z=1-z := by ring
  rw [he,norm_mul,show (r : ℂ)-1=((r-1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : r-1≤0),hz,mul_one] at h
  have hl := radial_chord_lower hr z hz
  linarith

theorem exp_radial_angle_factor (h θ : ℝ) :
    Complex.exp (⟨-h,θ⟩ : ℂ)=(Real.exp (-h) : ℂ)*Complex.exp (⟨0,θ⟩ : ℂ) := by
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

theorem log_argument_radial_lower {h θ : ℝ} (hh : 0≤h) :
    h*Real.exp (-h)≤‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖ := by
  have hz : ‖Complex.exp (⟨0,θ⟩ : ℂ)‖=1 := by rw [Complex.norm_exp]; simp
  have hl := radial_chord_lower (Real.exp_pos (-h)).le _ hz
  rw [← exp_radial_angle_factor] at hl
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) (Real.exp_pos (-h)).le
  have he : Real.exp h*Real.exp (-h)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [he] at hm
  nlinarith

theorem log_argument_angle_lower {h θ : ℝ} (hh : 0≤h) (hθ : |θ|≤Real.pi) :
    |θ|/Real.pi≤‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖ := by
  have hz : ‖Complex.exp (⟨0,θ⟩ : ℂ)‖=1 := by rw [Complex.norm_exp]; simp
  have hu := unit_chord_le_twice_radial_chord (Real.exp_pos (-h)).le
    (Real.exp_le_one_iff.mpr (by linarith)) _ hz
  rw [← exp_radial_angle_factor] at hu
  have he : (⟨0,θ⟩ : ℂ)=Complex.I*(θ : ℂ) := by apply Complex.ext <;> simp
  rw [he,norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ)<2)] at hu
  have hs := Real.mul_abs_le_abs_sin (x := θ/2) (by rw [abs_div]; norm_num; linarith : |θ/2|≤Real.pi/2)
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)] at hs
  have heq : 2/Real.pi*(|θ|/2)=|θ|/Real.pi := by ring
  rw [heq] at hs
  linarith

theorem radial_chord_upper {r : ℝ} (hr1 : r≤1) (z : ℂ) (hz : ‖z‖=1) :
    ‖1-(r : ℂ)*z‖≤1-r+‖1-z‖ := by
  have h := norm_add_le (((1-r : ℝ) : ℂ)*z) (1-z)
  have he : ((1-r : ℝ) : ℂ)*z+(1-z)=1-(r : ℂ)*z := by push_cast; ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-r),hz,mul_one] at h
  exact h

theorem log_argument_coordinate_upper {h θ : ℝ} (hh : 0≤h) :
    ‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖≤h+|θ| := by
  have hz : ‖Complex.exp (⟨0,θ⟩ : ℂ)‖=1 := by rw [Complex.norm_exp]; simp
  have hu := radial_chord_upper (Real.exp_le_one_iff.mpr (by linarith : -h≤0)) _ hz
  rw [← exp_radial_angle_factor] at hu
  have he : (⟨0,θ⟩ : ℂ)=Complex.I*(θ : ℂ) := by apply Complex.ext <;> simp
  have ha := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rw [← he,norm_sub_rev,Real.norm_eq_abs] at ha
  linarith [Real.add_one_le_exp (-h)]

theorem log_argument_coordinate_lower {h θ : ℝ} (hh : 0≤h) (hh1 : h≤1)
    (hθ : |θ|≤Real.pi) :
    max h |θ|≤(Real.exp 1+Real.pi)*‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖ := by
  have hr := log_argument_radial_lower hh (θ := θ)
  have ha := log_argument_angle_lower hh hθ
  have hp := Real.pi_pos
  have har : |θ|≤Real.pi*‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖ := by simpa only [mul_comm] using (div_le_iff₀ hp).mp ha
  have hm := mul_le_mul_of_nonneg_left hr (Real.exp_pos h).le
  have hexp : Real.exp h*Real.exp (-h)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hhbound : h≤Real.exp h*‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖ := by
    have heq : Real.exp h*(h*Real.exp (-h))=h := by
      calc
        _ = h*(Real.exp h*Real.exp (-h)) := by ring
        _ = h := by rw [hexp,mul_one]
    rw [heq] at hm
    exact hm
  have hmono := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh1)
    (norm_nonneg (1-Complex.exp (⟨-h,θ⟩ : ℂ)))
  apply max_le <;> nlinarith [norm_nonneg (1-Complex.exp (⟨-h,θ⟩ : ℂ)),Real.exp_pos (1 : ℝ)]

theorem cylinder_short_angle_dist_eq {h θ : ℝ} (hh : 0≤h) (hθ : |θ|≤Real.pi) :
    dist (h,(θ : AddCircle (2*Real.pi))) (0,(0 : AddCircle (2*Real.pi)))=max h |θ| := by
  have ha : |2*Real.pi|/2=Real.pi := by rw [abs_of_pos (by positivity : 0<2*Real.pi)]; ring
  have hn : ‖(θ : AddCircle (2*Real.pi))‖=|θ| :=
    (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity : 2*Real.pi≠0)).mpr (by rw [ha]; exact hθ)
  rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hh,dist_eq_norm,sub_zero,hn]

theorem log_argument_cylinder_distance_lower {h θ : ℝ} (hh : 0≤h) (hh1 : h≤1)
    (hθ : |θ|≤Real.pi) :
    dist (h,(θ : AddCircle (2*Real.pi))) (0,(0 : AddCircle (2*Real.pi)))≤
      (Real.exp 1+Real.pi)*‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖ := by
  rw [cylinder_short_angle_dist_eq hh hθ]
  exact log_argument_coordinate_lower hh hh1 hθ

theorem log_argument_cylinder_distance_upper {h θ : ℝ} (hh : 0≤h) (hθ : |θ|≤Real.pi) :
    ‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖≤
      2*dist (h,(θ : AddCircle (2*Real.pi))) (0,(0 : AddCircle (2*Real.pi))) := by
  rw [cylinder_short_angle_dist_eq hh hθ]
  have hu := log_argument_coordinate_upper (θ := θ) hh
  have h1 := le_max_left h |θ|
  have h2 := le_max_right h |θ|
  linarith

theorem abs_log_le_of_two_sided_comparison {x y C : ℝ}
    (hx : 0<x) (hy : 0<y) (hC : 1≤C) (hxy : x≤C*y) (hyx : y≤C*x) :
    |Real.log x|≤|Real.log y|+Real.log C := by
  have hC0 : 0<C := by linarith
  have h1 := Real.log_le_log hx hxy
  have h2 := Real.log_le_log hy hyx
  rw [Real.log_mul hC0.ne' hy.ne'] at h1
  rw [Real.log_mul hC0.ne' hx.ne'] at h2
  have hc := Real.log_nonneg hC
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le (Real.log y),le_abs_self (Real.log y)]

theorem abs_log_argument_le_cylinder_log_distance {h θ : ℝ} (hh : 0<h) (hh1 : h≤1)
    (hθ : |θ|≤Real.pi) :
    |Real.log ‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖|≤
      |Real.log (dist (h,(θ : AddCircle (2*Real.pi))) (0,(0 : AddCircle (2*Real.pi))))|+
        Real.log (Real.exp 1+Real.pi) := by
  have hc2 : 2≤Real.exp 1+Real.pi := by linarith [Real.add_one_le_exp (1 : ℝ),Real.pi_pos]
  have hy : 0<dist (h,(θ : AddCircle (2*Real.pi))) (0,(0 : AddCircle (2*Real.pi))) := by
    rw [cylinder_short_angle_dist_eq hh.le hθ]
    exact hh.trans_le (le_max_left _ _)
  have hl := log_argument_cylinder_distance_lower hh.le hh1 hθ
  have hu := log_argument_cylinder_distance_upper hh.le hθ
  have hx : 0<‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖ := by
    have hn := norm_nonneg (1-Complex.exp (⟨-h,θ⟩ : ℂ))
    by_contra hnot
    have hz : ‖1-Complex.exp (⟨-h,θ⟩ : ℂ)‖=0 := le_antisymm (le_of_not_gt hnot) hn
    rw [hz,mul_zero] at hl
    linarith
  apply abs_log_le_of_two_sided_comparison hx hy (by linarith) _ hl
  exact hu.trans (mul_le_mul_of_nonneg_right hc2 hy.le)

end Steklov.Realization.Analytic
