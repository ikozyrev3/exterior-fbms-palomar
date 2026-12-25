module

public import SteklovLean.Realization.Finite.RegularPolygonDoublingData

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false


/-- Original seven-group source path for arbitrary full shape variations. -/
def polygonShapePath (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (x a : ZMod gamma → ℝ) (t : ℝ) : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) :=
  (-doublingSourceGamma gamma b, ((gamma : ℝ)-1)/2,
    (fun _ => 1), (fun _ => realizationCriticalParameter 0),
    (fun i => t*x i), (fun i => regularPolygonPhase gamma i+t*a i), regularPolygonPhase b)


end SteklovLean.Realization.Finite


