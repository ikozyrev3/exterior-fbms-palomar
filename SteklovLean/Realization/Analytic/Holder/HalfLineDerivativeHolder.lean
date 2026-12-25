module

public import Mathlib.Analysis.Calculus.MeanValue
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzHolder

@[expose] public section

/-! Holder estimates from actual one-sided derivatives on the closed half-line. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set

theorem halfLine_derivative_holder_bound {f g : ℝ → ℝ} {a B L α : ℝ}
    (hL : 0≤L) (hBL : 2*B≤L) (hα0 : 0≤α) (hα1 : α≤1)
    (hf : ∀ t ∈ Ici a, HasDerivWithinAt f (g t) (Ici a) t)
    (hb : ∀ t ∈ Ici a, |f t|≤B) (hg : ∀ t ∈ Ici a, |g t|≤L)
    {x y : ℝ} (hx : a≤x) (hy : a≤y) : |f x-f y|≤L*|x-y|^α := by
  have hl (p q : Ici a) : |f p.val-f q.val|≤L*dist p q := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
      (fun t ht => by simpa only [Real.norm_eq_abs] using hg t ht)
      (convex_Ici a) q.property p.property
    simpa only [Real.norm_eq_abs,Subtype.dist_eq,Real.dist_eq] using h
  simpa only [Subtype.dist_eq,Real.dist_eq] using
    bounded_lipschitz_holder_bound hL hBL hα0 hα1
      (f := fun t : Ici a => f t.val) (fun t => hb t.val t.property) hl ⟨x,hx⟩ ⟨y,hy⟩

end Steklov.Realization.Analytic.Holder
