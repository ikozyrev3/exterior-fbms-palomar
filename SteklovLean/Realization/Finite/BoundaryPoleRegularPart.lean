module

public import SteklovLean.Realization.Finite.PoleFieldRegularPart

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- Actual boundary-field regular part, with the full positive remainder. -/
def boundaryCylinderPoleRegularPart (c : ℝ) (ϑ : AddCircle (2 * Real.pi))
    (q : HalfCylinder (Real.artanh c)) : ℝ :=
  radialW q.1 / (2 * criticality c) +
    greenPositiveRemainderSum c q.1 (Real.artanh c)
      (cylinderPoleCoordinates (boundaryCylinderPoint c ϑ) q).2 +
    logarithmicPoleCorrection (cylinderPoleCoordinates (boundaryCylinderPoint c ϑ) q)


end SteklovLean.Realization.Finite


