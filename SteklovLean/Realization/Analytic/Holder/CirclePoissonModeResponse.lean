module

public import SteklovLean.Realization.Analytic.Holder.CircleC2ModeJet
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSemigroup

@[expose] public section

/-! # Genuine Poisson response of the original circle harmonics, including radius one -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_872d30b9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circlePoissonFamily_mode {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) (sine : Bool) :
    circlePoissonFamily r (circleC2ModeValue n sine) = (r^n) • circleC2ModeValue n sine := by
  by_cases hr : r < 1
  · rw [circlePoissonFamily_eq hr0 hr]
    exact circlePoissonContinuousCLM_mode hr0 hr sine n
  · have he : r = 1 := le_antisymm hr1 (le_of_not_gt hr)
    simp [he]

end Steklov.Realization.Analytic.Holder
