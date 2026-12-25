module

public import SteklovLean.Realization.Analytic.FilledCorrectionPolynomialNorm
public import SteklovLean.Realization.Analytic.HoleResidualCorrectionSmallRadius

@[expose] public section

/-! Original-data full cylinder patch bound and its fixed-geometry smallness. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Filter

def holeCorrectionPatchBound (α : ℝ≥0) (δ L d t R N : ℝ) : ℝ :=
  25*max (holeResidualCorrectionValueBound α d t R N) 0+
    65*(filledCorrectionPolynomialConstant α δ L*(1/|d|)^41)*
      holeResidualSharpCompactConstant α*R*N

theorem holeCorrectionPatchBound_scale (α : ℝ≥0) (δ L d t R N : ℝ) (hN : 0≤N) :
    holeCorrectionPatchBound α δ L d t R N=N*holeCorrectionPatchBound α δ L d t R 1 := by
  unfold holeCorrectionPatchBound
  rw [holeResidualCorrectionValueBound_scale α d t R N]
  have hm : max (N*holeResidualCorrectionValueBound α d t R 1) 0=
      N*max (holeResidualCorrectionValueBound α d t R 1) 0 := by
    simpa only [mul_zero] using (mul_max_of_nonneg (holeResidualCorrectionValueBound α d t R 1) 0 hN).symm
  rw [hm]
  ring


end Steklov.Realization.Analytic
