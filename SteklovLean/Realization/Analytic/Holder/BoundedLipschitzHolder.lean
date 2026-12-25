module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Global real-valued Holder control from a bounded Lipschitz function,
without a diameter assumption on the domain. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder

theorem bounded_lipschitz_holder_bound {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {B L α : ℝ} (hL : 0≤L) (hBL : 2*B≤L) (hα0 : 0≤α) (hα1 : α≤1)
    (hb : ∀ x, |f x|≤B) (hl : ∀ x y, |f x-f y|≤L*dist x y) (x y : X) :
    |f x-f y|≤L*dist x y^α := by
  by_cases hd : dist x y≤1
  · exact (hl x y).trans (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one dist_nonneg hd hα1) hL)
  · have hp := Real.one_le_rpow (le_of_not_ge hd) hα0
    have hs := abs_sub (f x) (f y)
    have hm := mul_le_mul_of_nonneg_left hp hL
    nlinarith only [hs,hb x,hb y,hBL,hm]

end Steklov.Realization.Analytic.Holder
