module

public import SteklovLean.CatenoidIntrinsicGradHess
public import SteklovLean.Realization.Analytic.NeckScaledCatenoidDerivatives

@[expose] public section

/-! Uniform comparison of the actual physical catenoid scale on fixed-size
cylinder patches. The constants are independent of the waist radius. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Set
open SteklovLean.CatenoidIntrinsicGradHess

theorem hasDerivAt_log_catenoid_scale {a : ℝ} (ha : 0<a) (σ : ℝ) :
    HasDerivAt (fun t => Real.log (a*Real.cosh t)) (Real.tanh σ) σ := by
  have he : (fun t => Real.log (a*Real.cosh t)) =
      (fun t => Real.log a+Real.log (Real.cosh t)) := by
    funext t
    exact Real.log_mul ha.ne' (Real.cosh_pos t).ne'
  rw [he]
  exact (hasDerivAt_logCosh σ).const_add (Real.log a)

theorem abs_log_catenoid_scale_sub_le {a : ℝ} (ha : 0<a) (σ t : ℝ) :
    |Real.log (a*Real.cosh σ)-Real.log (a*Real.cosh t)| ≤ |σ-t| := by
  have hd (x : ℝ) := hasDerivAt_log_catenoid_scale ha x
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x∈(univ : Set ℝ)) => (hd x).differentiableAt)
    (fun x _ => by rw [(hd x).deriv,Real.norm_eq_abs]; exact (Real.abs_tanh_lt_one x).le)
    convex_univ (mem_univ t) (mem_univ σ)
  simpa only [Real.norm_eq_abs,one_mul] using! h

theorem catenoid_scale_le_exp_mul {a : ℝ} (ha : 0<a) (σ t : ℝ) :
    a*Real.cosh σ ≤ Real.exp |σ-t| *(a*Real.cosh t) := by
  have h := (le_abs_self (Real.log (a*Real.cosh σ)-Real.log (a*Real.cosh t))).trans
    (abs_log_catenoid_scale_sub_le ha σ t)
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_sub,Real.exp_log (mul_pos ha (Real.cosh_pos σ)),
    Real.exp_log (mul_pos ha (Real.cosh_pos t))] at he
  exact (div_le_iff₀ (mul_pos ha (Real.cosh_pos t))).mp he

theorem catenoid_scale_patch_comparison {a δ σ t : ℝ} (ha : 0<a) (hpatch : |σ-t|≤δ) :
    a*Real.cosh σ ≤ Real.exp δ*(a*Real.cosh t) ∧
    a*Real.cosh t ≤ Real.exp δ*(a*Real.cosh σ) := by
  constructor
  · exact (catenoid_scale_le_exp_mul ha σ t).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpatch) (by positivity))
  · exact (catenoid_scale_le_exp_mul ha t σ).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by simpa only [abs_sub_comm] using hpatch)) (by positivity))

theorem scaledCatenoidMetricCoefficient_patch_comparison {a δ σ t : ℝ} (ha : 0<a)
    (hpatch : |σ-t|≤δ) :
    scaledCatenoidMetricCoefficient a σ ≤ Real.exp (2*δ)*scaledCatenoidMetricCoefficient a t := by
  have h := (catenoid_scale_patch_comparison ha hpatch).1
  rw [scaledCatenoidMetricCoefficient_eq,scaledCatenoidMetricCoefficient_eq]
  have hs : (a*Real.cosh σ)^2 ≤ (Real.exp δ*(a*Real.cosh t))^2 :=
    pow_le_pow_left₀ (by positivity) h 2
  have he : Real.exp (2*δ) = Real.exp δ^2 := by
    rw [two_mul,Real.exp_add,pow_two]
  rw [he]
  exact hs.trans_eq (by ring)

end Steklov.Realization.Analytic.Neck
