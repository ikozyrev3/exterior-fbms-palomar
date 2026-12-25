module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonRadialHolder

@[expose] public section

/-! Radial same-exponent Holder control of the actual symmetric Green Hessian contribution. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_ce0c44a1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem globalPoissonRadialHolderConstant_nonneg {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) : 0 ≤ globalPoissonRadialHolderConstant α := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hD := globalPoissonDefectBound_nonneg α
  unfold globalPoissonRadialHolderConstant globalPoissonNearRadialConstant
  positivity


end Steklov.Realization.Analytic.Neck
