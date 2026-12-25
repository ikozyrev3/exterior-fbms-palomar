module

public import SteklovLean.Realization.Analytic.FilledOmegaC2Jet
public import SteklovLean.Realization.Analytic.HoleCorrectionPatchSmallRadius

@[expose] public section

/-! A fixed native multiplier factor preserves original-data full patch
smallness, including the article's positive coupled regime. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter

theorem filledOmegaC2JetBound_nonneg : 0≤filledOmegaC2JetBound :=
  (norm_nonneg _).trans (norm_filledOmegaC2Jet_le (d := 0) (α := 0)
    (FilledRange.of_nonneg le_rfl) (by norm_num) (by norm_num))

def filledNativePatchNormFactor : ℝ := 512*(1+8*filledOmegaC2JetBound)

theorem filledNativePatchNormFactor_pos : 0<filledNativePatchNormFactor := by
  unfold filledNativePatchNormFactor
  positivity [filledOmegaC2JetBound_nonneg]

theorem native_patch_scalar_domination (A : ℝ) {J : ℝ} (hJ : 0≤J) :
    512*(25*max A 0+65*(8*filledOmegaC2JetBound)*J)≤
      filledNativePatchNormFactor*(25*max A 0+65*J) := by
  have hp := mul_nonneg (filledOmegaC2JetBound_nonneg) (le_max_right A 0)
  unfold filledNativePatchNormFactor
  nlinarith only [hp,hJ]

def holeNativeCorrectionPatchBound (α : ℝ≥0) (δ L d t R N : ℝ) : ℝ :=
  filledNativePatchNormFactor*holeCorrectionPatchBound α δ L d t R N

theorem holeNativeCorrectionPatchBound_scale (α : ℝ≥0) (δ L d t R N : ℝ) (hN : 0≤N) :
    holeNativeCorrectionPatchBound α δ L d t R N=N*holeNativeCorrectionPatchBound α δ L d t R 1 := by
  unfold holeNativeCorrectionPatchBound
  rw [holeCorrectionPatchBound_scale α δ L d t R N hN]
  ring


end Steklov.Realization.Analytic
