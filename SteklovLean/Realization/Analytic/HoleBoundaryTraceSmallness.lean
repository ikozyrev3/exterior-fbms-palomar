module

public import SteklovLean.Realization.Analytic.HoleReflectedNativeSmallness

@[expose] public section

/-! Original-data reflected boundary trace coefficient, with fixed and
positive coupled smallness. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter

def holeBoundaryTraceErrorBound (α : ℝ≥0) (δ L d t R N : ℝ) : ℝ :=
  320*holeReflectedNativeCorrectionPatchBound α δ L d t R N


end Steklov.Realization.Analytic
