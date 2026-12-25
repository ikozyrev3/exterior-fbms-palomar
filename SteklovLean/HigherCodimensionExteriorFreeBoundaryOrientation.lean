module

public import SteklovLean.HigherCodimensionImmersionInducedMetric
public import SteklovLean.Paper1Input

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

@[expose] public section

/-!
This file is the version of the corresponding three-dimensional immersion module
for the ambient space `EuclideanSpace ℝ (Fin n)`; the proofs are the same.
-/

/-!
# Exterior free-boundary orientation for an actual immersion

At an actual boundary point of a
genuine immersion, unit length, radiality, and the exterior orientation determine the ambient
image of the outward conormal.  Applying an actual ambient coordinate differential gives
`d_ν x_i = -x_i` pointwise.

The final carrier-facing theorem uses only a semantic realization of the abstract trace and
conormal operators on all represented fields.  It does not assume the coordinate conormal
identity or an equality with the desired endpoint.
-/

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open Paper1Input

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- Pointwise geometric data for the exterior free-boundary orientation of an actual immersion.

`radial` is the free-boundary orthogonality statement after identifying the radial line, while
`exteriorOrientation` selects the negative radial direction.  Neither the ambient vector identity
nor any coordinate derivative identity is a field. -/
structure ExteriorFreeBoundaryPointData (F : C2Immersion n (M := M) I) (p : M) where
  outwardConormal : TangentSpace I p
  scale : ℝ
  position_unit : ‖F.toFun p‖ = 1
  ambientConormal_unit :
    ‖ambientDifferential F p outwardConormal‖ = 1
  radial :
    ambientDifferential F p outwardConormal = scale • F.toFun p
  exteriorOrientation : scale < 0

/-- Unit radial free-boundary geometry plus the exterior orientation determines the ambient
outward conormal exactly. -/
theorem ExteriorFreeBoundaryPointData.ambientDifferential_outwardConormal_eq_neg_position
    {F : C2Immersion n (M := M) I} {p : M}
    (G : ExteriorFreeBoundaryPointData F p) :
    ambientDifferential F p G.outwardConormal = -F.toFun p :=
  oriented_unit_collinear_eq_neg G.position_unit G.ambientConormal_unit G.radial
    G.exteriorOrientation


variable {Boundary W2 W0 B32 B12 : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]


end SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation

section AxiomCheck


end AxiomCheck
