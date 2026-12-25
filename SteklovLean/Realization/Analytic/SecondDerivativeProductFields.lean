module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Second product differentiation from genuine local derivative fields. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

theorem hasSecondDerivAt_product_fields {a x f2 g2 : ℝ} (hx : a<x)
    (f f1 g g1 : ℝ → ℝ)
    (hf : ∀ s, a<s → HasDerivAt f (f1 s) s)
    (hg : ∀ s, a<s → HasDerivAt g (g1 s) s)
    (hf1 : HasDerivAt f1 f2 x) (hg1 : HasDerivAt g1 g2 x) :
    HasDerivAt (fun s => deriv (fun t => f t*g t) s)
      (f2*g x+2*f1 x*g1 x+f x*g2) x := by
  have he : (fun s => deriv (fun t => f t*g t) s)=ᶠ[nhds x]
      (fun s => f1 s*g s+f s*g1 s) := by
    filter_upwards [Ioi_mem_nhds hx] with s hs
    exact ((hf s hs).mul (hg s hs)).deriv
  have hd : HasDerivAt (fun s => f1 s*g s+f s*g1 s)
      ((f2*g x+f1 x*g1 x)+(f1 x*g1 x+f x*g2)) x :=
    (hf1.mul (hg x hx)).add ((hf x hx).mul hg1)
  have hd' := hd.congr_of_eventuallyEq he
  exact hd'.congr_deriv (by ring)

end Steklov.Realization.Analytic
