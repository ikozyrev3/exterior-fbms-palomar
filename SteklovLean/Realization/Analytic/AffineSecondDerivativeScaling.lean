module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Actual first and second derivative scaling under affine real coordinates,
using only local C2 regularity at the image point. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic

theorem deriv_affine_scale {f : ℝ → ℝ} {k a x : ℝ}
    (hf : DifferentiableAt ℝ f (k*(x-a))) :
    deriv (fun t => f (k*(t-a))) x=k*deriv f (k*(x-a)) := by
  have hc : HasDerivAt (fun t : ℝ => k*(t-a)) k x := by
    simpa only [mul_one,id_eq] using! ((hasDerivAt_id x).sub_const a).const_mul k
  have hd : HasDerivAt (fun t => f (k*(t-a))) (deriv f (k*(x-a))*k) x :=
    hf.hasDerivAt.comp x hc
  rw [hd.deriv]
  ring

theorem second_deriv_affine_scale {f : ℝ → ℝ} {k a x : ℝ}
    (hf : ContDiffAt ℝ 2 f (k*(x-a))) :
    deriv (fun s => deriv (fun t => f (k*(t-a))) s) x=
      k^2*deriv (deriv f) (k*(x-a)) := by
  have hc (t : ℝ) : HasDerivAt (fun r : ℝ => k*(r-a)) k t := by
    simpa only [mul_one,id_eq] using! ((hasDerivAt_id t).sub_const a).const_mul k
  have hf1 := ((hf.derivWithin (by norm_num : (1 : ℕ∞ω)+1≤2)).differentiableAt (by norm_num)).hasDerivAt
  have hd := (hf1.comp x (hc x)).const_mul k
  have he : (fun s => deriv (fun t => f (k*(t-a))) s)=ᶠ[nhds x]
      (fun s => k*deriv f (k*(s-a))) := by
    have hnear := (hc x).continuousAt.eventually (hf.eventually (by norm_num))
    filter_upwards [hnear] with s hs
    exact deriv_affine_scale (hs.differentiableAt (by norm_num))
  exact ((hd.congr_of_eventuallyEq he).congr_deriv (by ring)).deriv

end Steklov.Realization.Analytic
