module

public import SteklovLean.Realization.Finite.BoundaryPoleSeriesJets
public import SteklovLean.Realization.Finite.NativeTwoPointCoordinates

@[expose] public section

noncomputable section

namespace SteklovLean.Realization.Finite

open Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Original P with independent interior evaluation and boundary source angles. -/
def boundaryCylinderTwoAnglePullback (c : ℝ) (base : AddCircle (2 * Real.pi))
    (t theta beta : ℝ) : ℝ :=
  boundaryCylinderPolePullback c (base + (beta : AddCircle (2 * Real.pi))) t (theta - beta)

/-- Original I with independent interior source and boundary evaluation angles. -/
def interiorBoundaryTwoAnglePullback (c : ℝ) (base : AddCircle (2 * Real.pi))
    (t theta beta : ℝ) : ℝ :=
  interiorCylinderPoleBoundaryPullback c (base + (beta : AddCircle (2 * Real.pi))) t (theta - beta)

/-- All three genuine coordinate derivatives; beta and theta vary independently. -/
def boundaryThreeCoordinateDerivative (m k l : ℕ) (f : ℝ → ℝ → ℝ → ℝ)
    (x theta beta : ℝ) : ℝ :=
  fourCoordinateMixedDerivative m 0 k l (fun u _ alpha b => f u alpha b) x 0 theta beta


attribute [local irreducible] boundaryCylinderTwoAnglePullback interiorBoundaryTwoAnglePullback boundaryThreeCoordinateDerivative


end SteklovLean.Realization.Finite


