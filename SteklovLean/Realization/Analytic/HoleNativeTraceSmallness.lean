module

public import SteklovLean.Realization.Analytic.HoleNativePatchSmallness

@[expose] public section

/-! Original-data compatible value/normal trace error coefficient:
fixed geometry and the article's positive coupled regime. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter

def holeNativeTraceErrorBound (α : ℝ≥0) (δ L d t R N : ℝ) : ℝ :=
  320*holeNativeCorrectionPatchBound α δ L d t R N


end Steklov.Realization.Analytic
