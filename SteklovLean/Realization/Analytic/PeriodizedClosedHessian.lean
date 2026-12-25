module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.HoleSeedPeriodizedOperator

@[expose] public section

/-! Actual Hessians of the periodized seed within the exterior of ALL
translated holes. Near the original cut, other translates vanish and the
all-hole domain agrees locally with the single closed exterior. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_b68c885d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


def holeCartesianPeriodizedValue (L R : ℝ) {α : ℝ≥0} (f : CircleC2Jet α)
    (p : ℝ×ℝ) : ℝ :=
  verticalPeriodization L (holeCartesianFixedCutoffComplexValue R f)
    (Complex.equivRealProdCLM.symm p)


end Steklov.Realization.Analytic
