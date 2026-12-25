module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! Exact unit-neck differential identities used to cancel the quadratic chart
term in the bridge construction of Section 6. -/
noncomputable section
set_option maxHeartbeats 800000
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite

/-- The quadratic Taylor term `Q(Y) = xY - |Y|² e₁/2` of the sphere chart. -/
def articleBridgeQuadraticTerm (Y : ExteriorAmbient) : ExteriorAmbient :=
  Y.ofLp 0 • Y - (‖Y‖ ^ 2 / 2) • sphereChartXAxis


end SteklovLean.Realization.Finite


