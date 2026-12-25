module

public import SteklovLean.Realization.Analytic.HoleBoundaryTraceSmallness

@[expose] public section

/-! Homogeneous original-data coefficient for the full compatible intrinsic
conormal error, with fixed-geometry and positive coupled smallness. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Filter

def holeConormalErrorBound (α : ℝ≥0) (δ L d t R N : ℝ) : ℝ :=
  256*(1+2*Real.exp 2)*R*(|poissonNormalHolderConstant α| *N+
    holeBoundaryTraceErrorBound α δ L d t R N)+holeBoundaryTraceErrorBound α δ L d t R N


end Steklov.Realization.Analytic
