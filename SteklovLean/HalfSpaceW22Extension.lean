module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import SteklovLean.HalfSpaceBoundaryChartGeometry

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.AllDirections
end SteklovLean.AllDirections
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Explicit second-order reflection at a flat boundary

Plain even reflection is not a `W²,²` extension unless the normal derivative has zero trace.  This
module instead uses the classical three-scale lower branch
`6 f(-t) - 32 f(-t/2) + 27 f(-t/3)`.  Its coefficients match the value and the first two normal
jets at the seam.  The determinant and restricted pushforward of every rescaling are proved, giving
explicit `L²` bounds for the value, both first slots, and all four ordered second slots.  The finite
extended jet is then passed to `AllDirections.exists_bump_all_second`, so one scalar bump controls
all seven slots.

The present repository's weak derivative predicate has only interior compact tests; it contains no
boundary trace/Green identity and no closure theorem for a half-space weak `W²,²` carrier.  Thus the
module proves the bounded extension and common mollification of the entire displayed `L²` jet, but
does not falsely identify those extended slots as weak derivatives of the extended value from the
interior weak identities alone.  That trace/closure seam is recorded as the remaining analytic
bridge to the true compact collar.
-/

open MeasureTheory Set Function
open scoped Convolution ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceW22Extension

open SteklovLean
open SteklovLean.WeakDeriv
open SteklovLean.AllDirections
open SteklovLean.HalfSpaceBoundaryChartGeometry

abbrev CoordinatePlane := Fin 2 → ℝ

/-- The harmless norm-forgetting coordinate equivalence from Mathlib's actual half-space ambient
model to the product-coordinate plane used for determinant computations. -/
noncomputable def modelCoordinateEquiv : HalfSpaceAmbient 2 ≃L[ℝ] CoordinatePlane :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)

@[simp] theorem modelCoordinateEquiv_apply (x : HalfSpaceAmbient 2) (i : Fin 2) :
    modelCoordinateEquiv x i = x i := rfl


end SteklovLean.HalfSpaceW22Extension

section AxiomCheck


end AxiomCheck
