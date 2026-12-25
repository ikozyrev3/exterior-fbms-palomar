module

public import SteklovLean.Realization.Analytic.Holder.IntervalJetDerivatives

@[expose] public section

/-! # Uniqueness of compatible interval jets from their value component
Nondegeneracy is essential: at a=b the integral equations do not determine
the derivative components. On a<b actual differentiation and continuity
identify them, including their endpoint traces.
-/

open scoped BoundedContinuousFunction NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

theorem intervalJet_ext {a b : ℝ} (hab : a < b) {α : ℝ≥0}
    {f g : IntervalJet hab.le α} (h : ∀ t : Interval a b, f.val.1 t = g.val.1 t) : f = g := by
  have h0 : f.val.1 = g.val.1 := DFunLike.ext _ _ h
  have hfun : jetFunction f = jetFunction g := by
    change intervalExtension hab.le f.val.1 = intervalExtension hab.le g.val.1
    rw [h0]
  have hfirst : Set.EqOn (jetFirst f) (jetFirst g) (Set.Ioo a b) := by
    intro t ht
    have heq := congrArg (fun F : ℝ → ℝ => deriv F t) hfun
    rwa [(hasDerivAt_jetFunction f ht).deriv, (hasDerivAt_jetFunction g ht).deriv] at heq
  have hfirstClosed := hfirst.closure (continuous_intervalExtension hab.le f.val.2.1)
    (continuous_intervalExtension hab.le g.val.2.1)
  rw [closure_Ioo hab.ne] at hfirstClosed
  have h1 : f.val.2.1 = g.val.2.1 := by
    apply DFunLike.ext
    intro t
    simpa only [jetFirst, intervalExtension_on_interval] using hfirstClosed t.property
  have hfirstFun : jetFirst f = jetFirst g := by
    change intervalExtension hab.le f.val.2.1 = intervalExtension hab.le g.val.2.1
    rw [h1]
  have hsecond : Set.EqOn (jetSecond f) (jetSecond g) (Set.Ioo a b) := by
    intro t ht
    have heq := congrArg (fun F : ℝ → ℝ => deriv F t) hfirstFun
    rwa [(hasDerivAt_jetFirst f ht).deriv, (hasDerivAt_jetFirst g ht).deriv] at heq
  have hsecondClosed := hsecond.closure (continuous_intervalExtension hab.le (values f.val.2.2))
    (continuous_intervalExtension hab.le (values g.val.2.2))
  rw [closure_Ioo hab.ne] at hsecondClosed
  have h2 : f.val.2.2 = g.val.2.2 := by
    apply source_ext
    intro t
    simpa only [jetSecond, intervalExtension_on_interval] using hsecondClosed t.property
  apply Subtype.ext
  exact Prod.ext h0 (Prod.ext h1 h2)

end Steklov.Realization.Analytic.Holder
