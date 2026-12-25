module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Exact second exponential conjugation under local C2 regularity alone. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic

theorem hasSecondDerivAt_product_fields_eventually {x f2 g2 : ℝ}
    (f f1 g g1 : ℝ → ℝ)
    (hf : ∀ᶠ s in nhds x, HasDerivAt f (f1 s) s)
    (hg : ∀ᶠ s in nhds x, HasDerivAt g (g1 s) s)
    (hf0 : HasDerivAt f (f1 x) x) (hg0 : HasDerivAt g (g1 x) x)
    (hf1 : HasDerivAt f1 f2 x) (hg1 : HasDerivAt g1 g2 x) :
    HasDerivAt (fun s => deriv (fun t => f t*g t) s)
      (f2*g x+2*f1 x*g1 x+f x*g2) x := by
  have he : (fun s => deriv (fun t => f t*g t) s)=ᶠ[nhds x]
      (fun s => f1 s*g s+f s*g1 s) := by
    filter_upwards [hf,hg] with s hs ht
    exact (hs.mul ht).deriv
  have hd : HasDerivAt (fun s => f1 s*g s+f s*g1 s)
      ((f2*g x+f1 x*g1 x)+(f1 x*g1 x+f x*g2)) x :=
    (hf1.mul hg0).add (hf0.mul hg1)
  exact (hd.congr_of_eventuallyEq he).congr_deriv (by ring)

theorem exponential_second_conjugation_contDiffAt {ψ u : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hu : ContDiffAt ℝ 2 u x) :
    Real.exp (-ψ x)*deriv (fun s => deriv (fun t => Real.exp (ψ t)*u t) s) x=
      deriv (deriv u) x+2*deriv ψ x*deriv u x+
        (deriv (deriv ψ) x+(deriv ψ x)^2)*u x := by
  have hψ0 := (hψ.differentiableAt (by norm_num)).hasDerivAt
  have hu0 := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hψ1 := ((hψ.derivWithin (by norm_num : (1 : ℕ∞ω)+1≤2)).differentiableAt (by norm_num)).hasDerivAt
  have hu1 := ((hu.derivWithin (by norm_num : (1 : ℕ∞ω)+1≤2)).differentiableAt (by norm_num)).hasDerivAt
  have hp : ∀ᶠ s in nhds x, HasDerivAt ψ (deriv ψ s) s :=
    (hψ.eventually (by norm_num)).mono (fun _ hs => (hs.differentiableAt (by norm_num)).hasDerivAt)
  have hq : ∀ᶠ s in nhds x, HasDerivAt u (deriv u s) s :=
    (hu.eventually (by norm_num)).mono (fun _ hs => (hs.differentiableAt (by norm_num)).hasDerivAt)
  have he0 : HasDerivAt (fun t => Real.exp (ψ t)) (deriv ψ x*Real.exp (ψ x)) x :=
    hψ0.exp.congr_deriv (by ring)
  have he : ∀ᶠ s in nhds x, HasDerivAt (fun t => Real.exp (ψ t)) (deriv ψ s*Real.exp (ψ s)) s :=
    hp.mono (fun _ hs => hs.exp.congr_deriv (by ring))
  have he1 : HasDerivAt (fun t => deriv ψ t*Real.exp (ψ t))
      ((deriv (deriv ψ) x+(deriv ψ x)^2)*Real.exp (ψ x)) x :=
    (hψ1.mul he0).congr_deriv (by ring)
  have hd := (hasSecondDerivAt_product_fields_eventually (fun t => Real.exp (ψ t))
    (fun t => deriv ψ t*Real.exp (ψ t)) u (deriv u) he hq he0 hu0 he1 hu1).deriv
  rw [hd]
  have hc : Real.exp (-ψ x)*Real.exp (ψ x)=1 := by rw [← Real.exp_add]; simp
  linear_combination (deriv (deriv u) x+2*deriv ψ x*deriv u x+
    (deriv (deriv ψ) x+(deriv ψ x)^2)*u x)*hc

end Steklov.Realization.Analytic
