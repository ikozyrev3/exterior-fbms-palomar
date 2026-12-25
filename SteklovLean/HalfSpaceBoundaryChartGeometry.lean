module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import SteklovLean.ImmersionInducedMetric

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionDifferentialInjective
end SteklovLean.ImmersionDifferentialInjective
namespace SteklovLean.IntrinsicExteriorFreeBoundaryGeometry
end SteklovLean.IntrinsicExteriorFreeBoundaryGeometry

@[expose] public section

/-!
# A half-space chart constructor for the exterior free-boundary conormal

Mathlib supplies the Euclidean half-space model `𝓡∂ n`, but it does not currently construct
the Riemannian outward conormal of a manifold boundary.  This file isolates the missing API at the
level of an adapted local half-space parametrization.  The outward coordinate axis is normalized
in the induced metric, and the inward curve is obtained by travelling along the opposite,
rescaled half-space axis.

The datum records the derivative of the full chart parametrization `F ∘ chartInv`, not the
derivative of the final one-dimensional curve.  The latter is proved by the ordinary chain rule.
No radial multiplier, sign, equation `dF(nu) = -F`, or coordinate conormal identity is a field.
-/

open Manifold Set Filter
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.HalfSpaceBoundaryChartGeometry

open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionDifferentialInjective
open SteklovLean.IntrinsicExteriorFreeBoundaryGeometry

variable {n : ℕ} [NeZero n]

/-- The ambient vector space of the standard `n`-dimensional half-space model. -/
abbrev HalfSpaceAmbient (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit coordinate vector pointing into the standard half-space `{x₀ ≥ 0}`. -/
noncomputable def inwardAxis : HalfSpaceAmbient n :=
  EuclideanSpace.single 0 1

/-- The coordinate vector pointing out of the standard half-space. -/
noncomputable def outwardAxis : HalfSpaceAmbient n :=
  -inwardAxis (n := n)

/-- The coordinate tangent space of the boundary hyperplane. -/
def IsBoundaryTangent (v : HalfSpaceAmbient n) : Prop :=
  v 0 = 0

/-- The closed source half-space used by the extended local chart. -/
def sourceHalfSpace : Set (HalfSpaceAmbient n) :=
  {v | 0 ≤ v 0}

@[simp]
theorem inwardAxis_apply_zero : inwardAxis (n := n) 0 = 1 := by
  simp [inwardAxis]

@[simp]
theorem norm_inwardAxis : ‖inwardAxis (n := n)‖ = 1 := by
  simp [inwardAxis]


variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- Minimal adapted half-space chart data at an exterior free boundary.

The chart is centered at `0`, a boundary point of the source half-space.  Its first coordinate is
assumed boundary-normal for the induced metric.  `chartImmersion_hasFDerivAt` is the explicit
`n`-dimensional chart derivative; the derivative of the final inward curve is not assumed.
`exterior_halfspace` is the local exterior-domain statement, written on the extended chart. -/
structure ExteriorFreeBoundaryHalfSpaceChartData
    (F : C2Immersion (M := M) (𝓡∂ n)) where
  chartInv : HalfSpaceAmbient n → M
  chartAmbientDerivative : HalfSpaceAmbient n →L[ℝ] Ambient3
  chartImmersion_hasFDerivAt :
    HasFDerivAt (F.toFun ∘ chartInv)
      chartAmbientDerivative 0
  chartAmbientDerivative_eq : ∀ v : HalfSpaceAmbient n,
    chartAmbientDerivative v =
      ambientDifferential F (chartInv 0)
        (v : TangentSpace (𝓡∂ n) (chartInv 0))
  position_unit : ‖F.toFun (chartInv 0)‖ = 1
  boundary_normal : ∀ v : TangentSpace (𝓡∂ n) (chartInv 0),
    IsBoundaryTangent v →
      firstFundamentalForm F (chartInv 0)
        (outwardAxis (n := n) : TangentSpace (𝓡∂ n) (chartInv 0)) v = 0
  meetsSphereOrthogonally : ∀ w : Ambient3,
    (inner ℝ (F.toFun (chartInv 0)) w : ℝ) = 0 →
      (inner ℝ (ambientDifferential F (chartInv 0)
        (outwardAxis (n := n) : TangentSpace (𝓡∂ n) (chartInv 0))) w : ℝ) = 0
  exterior_halfspace :
    IsLocalMinOn (fun y ↦ ‖F.toFun (chartInv y)‖ ^ 2) sourceHalfSpace 0

namespace ExteriorFreeBoundaryHalfSpaceChartData

variable {F : C2Immersion (M := M) (𝓡∂ n)}
    (G : ExteriorFreeBoundaryHalfSpaceChartData F)


end ExteriorFreeBoundaryHalfSpaceChartData

end SteklovLean.HalfSpaceBoundaryChartGeometry

section AxiomCheck


end AxiomCheck
