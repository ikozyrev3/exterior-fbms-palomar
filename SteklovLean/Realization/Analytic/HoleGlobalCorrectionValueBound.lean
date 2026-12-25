module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledGreenMassLogEstimate
public import SteklovLean.Realization.Analytic.HoleResidualSharpCompactSource

@[expose] public section

/-! Global ORIGINAL-data point-value coefficient with explicit native
observation coordinate. It preserves source radius gain at every fixed
observation, and does not impose a near-source observation disk. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter

def holeGlobalCorrectionValueBound (α : ℝ≥0) (d t u R N : ℝ) : ℝ :=
  let k := filledDoublingScale d t
  let D := k*(|u-t|+Real.pi)
  let M := Real.pi*holeResidualSharpCompactConstant α*R*N+
    (2+|Real.log R|/Real.log 2)*(4*Real.pi*holeGlobalMetricResidualConstant α*R*N)
  let B := Real.pi*holeResidualSharpCompactConstant α*R*(3+|Real.log R|)*N+
    (1+|Real.log R|+Real.log (D+2*Real.pi*k+2))*M
  let H := 3*B+(|Real.log k|+Real.log 2)*M
  (filledGreenStripMassCoefficient d (t+8)*((12*Real.exp 8)*M)+
    2*((12*Real.exp 8)*H))/(2*Real.pi)

theorem holeGlobalCorrectionValueBound_scale (α : ℝ≥0) (d t u R N : ℝ) :
    holeGlobalCorrectionValueBound α d t u R N=N*holeGlobalCorrectionValueBound α d t u R 1 := by
  unfold holeGlobalCorrectionValueBound
  ring


end Steklov.Realization.Analytic
