module

public import SteklovLean.Realization.Analytic.FilledDoublingScaleVariation
public import SteklovLean.Realization.Analytic.HomogeneousCutNormalIdentity

@[expose] public section

/-! Genuine induced-metric cut conormal and its one-sided physical radial
trace. No two-sided regularity of the exterior seed at the cut is assumed. -/
noncomputable section
open scoped NNReal RealInnerProductSpace
namespace Steklov.Realization.Analytic
open Holder Neck SteklovLean.ImmersionInducedMetric Set


def filledPhysicalCutScaledConormalTrace (d k : ℝ) (base : ℝ×ℝ)
    (θ : AddCircle (2*Real.pi)) (R : ℝ) (u : (ℝ×ℝ)→ℝ) : ℝ :=
  -(R*k/filledDoublingScale d (filledPhysicalRadialCurve k base θ R).1)*
    derivWithin (fun r ↦ u (filledPhysicalRadialCurve k base θ r)) (Ici R) R


theorem filledPhysicalCutScaledConormalTrace_factor (d k R : ℝ) (base : ℝ×ℝ)
    (θ : AddCircle (2*Real.pi)) (u : (ℝ×ℝ)→ℝ) :
    filledPhysicalCutScaledConormalTrace d k base θ R u=
      (k/filledDoublingScale d (filledPhysicalRadialCurve k base θ R).1)*
        (-R*derivWithin (fun r ↦ u (filledPhysicalRadialCurve k base θ r)) (Ici R) R) := by
  unfold filledPhysicalCutScaledConormalTrace
  ring


theorem filledDoubling_scale_ratio_variation {d s t : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (hst : |s-t|≤2) :
    |filledDoublingScale d s/filledDoublingScale d t-1|≤Real.exp 2*|s-t| := by
  have hs := filledDoublingScale_pos_all hd0 hd s
  have ht := filledDoublingScale_pos_all hd0 hd t
  have hl : |Real.log (filledDoublingScale d s)-Real.log (filledDoublingScale d t)|≤|s-t| :=
    abs_log_catenoid_scale_sub_le (filledDoublingWaist_pos hd0 hd) s t
  have h := abs_exp_sub_one_le_exp_two (hl.trans hst)
  rw [Real.exp_sub,Real.exp_log hs,Real.exp_log ht] at h
  exact h.trans (mul_le_mul_of_nonneg_left hl (Real.exp_pos 2).le)

theorem filledPhysicalCutConormal_factor_error {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hR0 : 0≤R) (hR1 : R≤1) (θ : AddCircle (2*Real.pi)) :
    |filledDoublingScale d t0.val/
      filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t0.val) (t0.val,θ0) θ R).1-1|≤
      (2*Real.exp 2)*R := by
  let k := filledDoublingScale d t0.val
  let t := (filledPhysicalRadialCurve k (t0.val,θ0) θ R).1
  have hk : 0<k := filledDoublingScale_pos hd0 hd t0.property
  have he : |t0.val-t|=|R*circleCosine (2*Real.pi) 1 θ/k| := by
    change |t0.val-(t0.val+(R*1*circleCosine (2*Real.pi) 1 θ)/k)|=_
    rw [mul_one,show t0.val-(t0.val+R*circleCosine (2*Real.pi) 1 θ/k)=
      -(R*circleCosine (2*Real.pi) 1 θ/k) by ring,abs_neg]
  have hd1 : |t0.val-t|≤R/k := by
    rw [he,abs_div,abs_mul,abs_of_nonneg hR0,abs_of_pos hk]
    exact div_le_div_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_circleCosine_le_one _ _ θ) hR0) hk.le
  have hd2 : |t0.val-t|≤2*R := by
    have hi : k⁻¹≤2 := filledDoublingScale_inverse_bound hd0 hd t0.property
    have hm := mul_le_mul_of_nonneg_left hi hR0
    rw [← div_eq_mul_inv] at hm
    exact hd1.trans (hm.trans_eq (by ring))
  have h := filledDoubling_scale_ratio_variation hd0 hd (hd2.trans (by linarith : 2*R≤2))
  exact h.trans ((mul_le_mul_of_nonneg_left hd2 (Real.exp_pos 2).le).trans_eq (by ring))

end Steklov.Realization.Analytic
