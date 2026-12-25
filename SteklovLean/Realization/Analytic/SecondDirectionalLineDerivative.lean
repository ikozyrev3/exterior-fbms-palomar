module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! Actual one-variable second derivatives along affine lines read the
second Frechet derivative under local C2 regularity. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem second_fderiv_eq_line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {c : ℝ → E} {v : E} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (c t)) (hc : ∀ s, HasDerivAt c v s) :
    fderiv ℝ (fun q => fderiv ℝ f q v) (c t) v=
      deriv (fun s => deriv (fun r => f (c r)) s) t := by
  have hfd : ContDiffAt ℝ 1 (fun q => fderiv ℝ f q) (c t) :=
    hf.fderiv_right (by norm_num)
  have hg : DifferentiableAt ℝ (fun q => fderiv ℝ f q v) (c t) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp (c t) hfd).differentiableAt (by norm_num)
  have hd := hg.hasFDerivAt.comp_hasDerivAt t (hc t)
  have he : (fun s => deriv (fun r => f (c r)) s)=ᶠ[nhds t]
      (fun s => fderiv ℝ f (c s) v) := by
    have hnear := (hc t).continuousAt.eventually (hf.eventually (by norm_num))
    filter_upwards [hnear] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hc s)).deriv
  exact (hd.congr_of_eventuallyEq he).deriv.symm

theorem second_fderiv_eq_radial_deriv {f : (ℝ × ℝ) → ℝ} (p : ℝ × ℝ)
    (hf : ContDiffAt ℝ 2 f p) :
    fderiv ℝ (fun q => fderiv ℝ f q (1,0)) p (1,0)=
      deriv (fun s => deriv (fun r => f (r,p.2)) s) p.1 := by
  exact second_fderiv_eq_line_deriv hf
    (fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2))

theorem second_fderiv_eq_angular_deriv {f : (ℝ × ℝ) → ℝ} (p : ℝ × ℝ)
    (hf : ContDiffAt ℝ 2 f p) :
    fderiv ℝ (fun q => fderiv ℝ f q (0,1)) p (0,1)=
      deriv (fun φ => deriv (fun β => f (p.1,β)) φ) p.2 := by
  exact second_fderiv_eq_line_deriv hf
    (fun s => (hasDerivAt_const s p.1).prodMk (hasDerivAt_id s))

end Steklov.Realization.Analytic
