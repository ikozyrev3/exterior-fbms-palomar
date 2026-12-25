module

public import SteklovLean.Realization.Analytic.FilledCorrectionPolynomialNorm
public import SteklovLean.Realization.Analytic.FilledOmegaC2Jet
public import SteklovLean.Realization.Analytic.HoleGlobalCorrectionValueBound

@[expose] public section

/-! Native Omega finite-strip scaled C2,alpha coefficient, preserving source
radius gain; the native forward step may be any positive h<=R/4. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter

def holeGlobalNativeStripPatchBound (α : ℝ≥0) (δ L d t b R N : ℝ) : ℝ :=
  25*max (holeGlobalCorrectionValueBound α d t
    (t+(|filledDoublingA d-t|+|b+1-t|)) R N) 0+
    65*(8*filledOmegaC2JetBound*(filledCorrectionPolynomialConstant α δ L*(1/|d|)^41))*holeResidualSharpCompactConstant α*R*N

theorem holeGlobalNativeStripPatchBound_scale (α : ℝ≥0) (δ L d t b R N : ℝ) (hN : 0≤N) :
    holeGlobalNativeStripPatchBound α δ L d t b R N=N*holeGlobalNativeStripPatchBound α δ L d t b R 1 := by
  unfold holeGlobalNativeStripPatchBound
  rw [holeGlobalCorrectionValueBound_scale]
  have hm : max (N*holeGlobalCorrectionValueBound α d t (t+(|filledDoublingA d-t|+|b+1-t|)) R 1) 0=
      N*max (holeGlobalCorrectionValueBound α d t (t+(|filledDoublingA d-t|+|b+1-t|)) R 1) 0 := by
    simpa only [mul_zero] using (mul_max_of_nonneg
      (holeGlobalCorrectionValueBound α d t (t+(|filledDoublingA d-t|+|b+1-t|)) R 1) 0 hN).symm
  rw [hm]
  ring

theorem holeGlobalNativeStripPatchBound_data_norm_le (α : ℝ≥0) (δ L d t b R n m : ℝ)
    (hn : 0≤n) (hnm : n≤m) :
    holeGlobalNativeStripPatchBound α δ L d t b R n≤m*|holeGlobalNativeStripPatchBound α δ L d t b R 1| := by
  rw [holeGlobalNativeStripPatchBound_scale α δ L d t b R n hn]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hn).trans
    (mul_le_mul_of_nonneg_right hnm (abs_nonneg _))


end Steklov.Realization.Analytic
