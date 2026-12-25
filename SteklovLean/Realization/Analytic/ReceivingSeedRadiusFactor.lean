module

public import SteklovLean.Realization.Analytic.ReceivingHalfFullTraceBudget

@[expose] public section

/-! EXACT source-radius gain in full seed budgets, with receiving geometry
kept independent. Unit source radius here is ONLY a numeric coefficient. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem receivingHalfSeedValueC2BudgetWith_radius_scale (α : ℝ≥0) (Hs Ks Kh R b ρ m : ℝ)
    (hR : 0≤R) :
    receivingHalfSeedValueC2BudgetWith α Hs Ks Kh R b ρ m=
      R*receivingHalfSeedValueC2BudgetWith α Hs Ks Kh 1 b ρ m := by
  unfold receivingHalfSeedValueC2BudgetWith
  dsimp only
  rw [mul_max_of_nonneg _ _ hR,mul_max_of_nonneg _ _ hR,mul_max_of_nonneg _ _ hR]
  congr 1
  · unfold holeExteriorSeedValueBound
    ring
  · congr 1
    · unfold holeSeedGradientBound
      ring
    · congr 1 <;> unfold holeSeedGradientBound <;> ring

theorem receivingHalfSeedConormalC1BudgetWith_radius_scale (α : ℝ≥0) (Hs Ks Kh R b a S m : ℝ)
    (hR : 0≤R) :
    receivingHalfSeedConormalC1BudgetWith α Hs Ks Kh R b a S m=
      R*receivingHalfSeedConormalC1BudgetWith α Hs Ks Kh 1 b a S m := by
  unfold receivingHalfSeedConormalC1BudgetWith
  dsimp only
  rw [mul_left_comm R,mul_left_comm R]
  congr 1
  congr 1
  rw [mul_max_of_nonneg _ _ hR,mul_max_of_nonneg _ _ hR,mul_max_of_nonneg _ _ hR]
  congr 1 <;> congr 1 <;> unfold holeSeedGradientBound <;> ring

end Steklov.Realization.Analytic
