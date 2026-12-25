module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import SteklovLean.HuberOssermanGraphCarrier

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.CoordinateWeightedIntegrability
end SteklovLean.CoordinateWeightedIntegrability
namespace SteklovLean.ImmersionCoordinates
end SteklovLean.ImmersionCoordinates

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Value growth of ambient coordinates on a regular graph end

This file extracts the actual coordinate-value estimate needed by the weighted-integrability
layer.  A supplied graph height on the Euclidean plane is restricted to the literal exterior
graph-cylinder carrier.  Its source-shaped regular-end residual is the already defined
`RegularEndGraph.cartesianRegularResidual`; an `O(|X|⁻²)` bound on that residual implies a
uniform `C exp(t)` bound for every actual ambient coordinate on the positive logarithmic tail.

The two planar coordinates are controlled by the exact pole radius.  The height coordinate uses
the literal logarithmic, constant, dipole, and residual terms; the final exponential estimate is
not assumed.  No gradient, Hessian, harmonicity, measure transport, or weighted Sobolev membership
is claimed.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace SteklovLean.RegularEndCoordinateGrowth

open CoordinateWeightedIntegrability
open HuberOssermanGraphCarrier
open ImmersionCoordinates
open RegularEndGraph


/-- A typed positive part of the existing exterior graph-cylinder domain. -/
abbrev positiveExteriorCylinderDomain (R : ℝ) :=
  {p : exteriorCylinderDomain R // 0 < (p.1.1 : ℝ)}


end SteklovLean.RegularEndCoordinateGrowth

section AxiomCheck


end AxiomCheck
