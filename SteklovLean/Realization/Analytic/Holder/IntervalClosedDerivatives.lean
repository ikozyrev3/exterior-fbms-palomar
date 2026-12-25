module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import SteklovLean.Realization.Analytic.Holder.IntervalJetDerivatives

@[expose] public section

/-! Genuine within derivatives of compatible interval jets, including both endpoints. -/
noncomputable section
open scoped BoundedContinuousFunction NNReal
namespace Steklov.Realization.Analytic.Holder
open Set

theorem hasDerivWithinAt_of_closed_interval_compat {a b : ℝ} (hab : a ≤ b)
    (f g : Interval a b →ᵇ ℝ)
    (h : ∀ x y : Interval a b, f y-f x = intervalIntegralCLM hab x y g)
    (t : Interval a b) :
    HasDerivWithinAt (intervalExtension hab f) (g t) (Icc a b) t.val := by
  let z : Interval a b := ⟨a,le_rfl,hab⟩
  have hc := continuous_intervalExtension hab g
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t.val)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (f z)
  rw [intervalExtension_on_interval hab g t] at hd
  apply hd.hasDerivWithinAt.congr_of_mem
  · intro x hx
    have he := h z ⟨x,hx⟩
    change f ⟨x,hx⟩-f z = ∫ s in a..x, intervalExtension hab g s at he
    change intervalExtension hab f x = f z+∫ s in a..x, intervalExtension hab g s
    rw [intervalExtension_on_interval hab f ⟨x,hx⟩]
    linarith
  · exact t.property

theorem intervalJet_hasDerivWithinAt {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0}
    (f : IntervalJet hab α) (t : Interval a b) :
    HasDerivWithinAt (jetFunction f) (f.val.2.1 t) (Icc a b) t.val :=
  hasDerivWithinAt_of_closed_interval_compat hab _ _ (fun x y => (f.property x y).1) t

theorem intervalJet_first_hasDerivWithinAt {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0}
    (f : IntervalJet hab α) (t : Interval a b) :
    HasDerivWithinAt (jetFirst f) (values f.val.2.2 t) (Icc a b) t.val :=
  hasDerivWithinAt_of_closed_interval_compat hab _ _ (fun x y => (f.property x y).2) t

end Steklov.Realization.Analytic.Holder
