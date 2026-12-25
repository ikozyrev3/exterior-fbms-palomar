module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! Actual second derivative of a scalar along a C2 curve, from local
regularity and actual velocity/acceleration fields. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem hasSecondDerivAt_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {c v : ℝ → E} {a : E} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (c t)) (hc : ∀ s, HasDerivAt c (v s) s)
    (hv : HasDerivAt v a t) :
    HasDerivAt (fun s => deriv (fun r => f (c r)) s)
      ((fderiv ℝ (fderiv ℝ f) (c t) (v t)) (v t)+fderiv ℝ f (c t) a) t := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (c t) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1≤2)).differentiableAt (by norm_num)
  have hd := (hdf.hasFDerivAt.comp_hasDerivAt t (hc t)).clm_apply hv
  have he : (fun s => deriv (fun r => f (c r)) s)=ᶠ[nhds t]
      (fun s => fderiv ℝ f (c s) (v s)) := by
    have hnear := (hc t).continuousAt.eventually (hf.eventually (by norm_num))
    filter_upwards [hnear] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hc s)).deriv
  exact hd.congr_of_eventuallyEq he

theorem second_fderiv_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p) (v w : E) :
    fderiv ℝ (fun q => fderiv ℝ f q v) p w=(fderiv ℝ (fderiv ℝ f) p w) v := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1≤2)).differentiableAt (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hdf.hasFDerivAt
  change HasFDerivAt (fun q => fderiv ℝ f q v) _ p at h
  rw [h.fderiv]
  rfl

end Steklov.Realization.Analytic
