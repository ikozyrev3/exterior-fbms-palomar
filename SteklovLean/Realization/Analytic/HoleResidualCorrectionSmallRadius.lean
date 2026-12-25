module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledGreenMassLogEstimate
public import SteklovLean.Realization.Analytic.HoleResidualSharpCompactSource

@[expose] public section

/-! The actual value-bound coefficient tends to zero with the hole radius,
for fixed geometric centre and parameter. No centre-uniformity is asserted. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter

def holeResidualCorrectionValueBound (α : ℝ≥0) (d t R N : ℝ) : ℝ :=
  let k := filledDoublingScale d t
  let M := Real.pi*holeResidualSharpCompactConstant α*R*N+
    (2+|Real.log R|/Real.log 2)*(4*Real.pi*holeGlobalMetricResidualConstant α*R*N)
  let B := Real.pi*holeResidualSharpCompactConstant α*R*(3+|Real.log R|)*N+
    (1+|Real.log R|+Real.log (4+2*Real.pi*k))*M
  let H := 3*B+(|Real.log k|+Real.log 2)*M
  (filledGreenStripMassCoefficient d (t+8)*((12*Real.exp 8)*M)+
    2*((12*Real.exp 8)*H))/(2*Real.pi)

theorem tendsto_radius_abs_log_pow_zero (n : ℕ) :
    Tendsto (fun R : ℝ => R*|Real.log R|^n) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
    (by norm_num : (-1 : ℝ)<0)).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast,Real.rpow_neg_one,div_inv_eq_mul,mul_comm] using h


theorem holeResidualCorrectionValueBound_scale (α : ℝ≥0) (d t R N : ℝ) :
    holeResidualCorrectionValueBound α d t R N=N*holeResidualCorrectionValueBound α d t R 1 := by
  unfold holeResidualCorrectionValueBound
  ring


end Steklov.Realization.Analytic
