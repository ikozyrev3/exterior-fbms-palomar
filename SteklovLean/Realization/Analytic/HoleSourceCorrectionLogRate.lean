module

public import SteklovLean.Realization.Analytic.HoleGlobalCorrectionLogRate
public import SteklovLean.Realization.Analytic.HoleResidualCorrectionSmallRadius

@[expose] public section

/-! Quantitative log-squared radius profile for SOURCE-cut errors.
All estimates concern the existing named upper bounds and retain the
original data and true induced-metric conormal normalization. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def holeResidualCorrectionLogCoefficients (α : ℝ≥0) (d t N : ℝ) : ℝ×ℝ×ℝ :=
  let A := Real.pi*holeResidualSharpCompactConstant α*N
  let W := 4*Real.pi*holeGlobalMetricResidualConstant α*N
  let m0 := A+2*W
  let m1 := W/Real.log 2
  let k := filledDoublingScale d t
  let K := filledGreenStripMassCoefficient d (t+8)+6+
    6*Real.log (4+2*Real.pi*k)+2*(|Real.log k|+Real.log 2)
  let Q := 12*Real.exp 8/(2*Real.pi)
  (Q*(18*A+K*m0),Q*(6*A+K*m1+6*m0),Q*6*m1)

theorem holeResidualCorrectionValueBound_quadratic_log (α : ℝ≥0) (d t R N : ℝ) :
    let p := holeResidualCorrectionLogCoefficients α d t N
    holeResidualCorrectionValueBound α d t R N=
      p.1*R+p.2.1*(R*|Real.log R|)+p.2.2*(R*|Real.log R|^2) := by
  unfold holeResidualCorrectionLogCoefficients holeResidualCorrectionValueBound
  ring

def holeResidualCorrectionLogRateConstant (α : ℝ≥0) (d t N : ℝ) : ℝ :=
  let p := holeResidualCorrectionLogCoefficients α d t N
  |p.1|+|p.2.1|+|p.2.2|

theorem holeResidualCorrectionLogRateConstant_nonneg (α : ℝ≥0) (d t N : ℝ) :
    0≤holeResidualCorrectionLogRateConstant α d t N := by
  exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

theorem abs_holeResidualCorrectionValueBound_le_log_rate (α : ℝ≥0) (d t R N : ℝ) (hR : 0≤R) :
    |holeResidualCorrectionValueBound α d t R N|≤
      holeResidualCorrectionLogRateConstant α d t N*R*(1+|Real.log R|)^2 := by
  rw [holeResidualCorrectionValueBound_quadratic_log]
  exact abs_quadratic_log_profile_le hR (abs_nonneg _) _ _ _

end Steklov.Realization.Analytic
