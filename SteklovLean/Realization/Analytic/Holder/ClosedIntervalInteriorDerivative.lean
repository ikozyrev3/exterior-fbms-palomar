module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! # Continuous interior derivative pairs have genuine closed within derivatives -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder

theorem hasDerivWithinAt_of_continuous_interior {a b : ℝ} (_hab : a ≤ b)
    {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (G x) x) (t : Set.Icc a b) :
    HasDerivWithinAt F (G t.val) (Set.Icc a b) t.val := by
  have hFTC (x : Set.Icc a b) : F x.val = F a+∫ y in a..x.val, G y := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le x.property.1 hF.continuousOn
      (fun y hy => hd y ⟨hy.1,lt_of_lt_of_le hy.2 x.property.2⟩) (hG.intervalIntegrable a x.val)
    linarith only [he]
  have hi := (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable a t.val)
    hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt).const_add (F a)
  apply hi.hasDerivWithinAt.congr_of_mem
  · intro x hx
    exact hFTC ⟨x,hx⟩
  · exact t.property

end Steklov.Realization.Analytic.Holder
