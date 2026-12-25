module

public import SteklovLean.Realization.Analytic.HoleGlobalMetricNormalizedResidual

@[expose] public section

/-! A genuine compact residual extension with the required scale-R
inverse-radius bound throughout the hole, preserving the entire exterior. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_abcbe50b_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeResidualSharpCompactConstant (α : ℝ≥0) : ℝ :=
  10*max 2 (filledRadialCutoffBound 1)*holeGlobalMetricResidualConstant α

theorem holeResidualSharpCompactConstant_nonneg {α : ℝ≥0} (hα : 0<(α : ℝ)) :
    0≤holeResidualSharpCompactConstant α :=
  mul_nonneg (by positivity) (holeGlobalMetricResidualConstant_nonneg hα)


end Steklov.Realization.Analytic
