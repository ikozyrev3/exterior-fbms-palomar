module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ChartLocalH2
end SteklovLean.ChartLocalH2
namespace SteklovLean.ClosableManifold
end SteklovLean.ClosableManifold
namespace SteklovLean.ImmersionPullbackMetric
end SteklovLean.ImmersionPullbackMetric
namespace SteklovLean.SecondOrderPre
end SteklovLean.SecondOrderPre
namespace SteklovLean.WeakCotangentGluing
end SteklovLean.WeakCotangentGluing
namespace SteklovLean.WeakCotangentTransition
end SteklovLean.WeakCotangentTransition
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# A genuinely weak weighted second-order carrier

This file deliberately avoids `HasContGrad`, `grad_contMDiff`, and
`StrongHilbertSchmidtData`.  An element consists of a scalar representative, an intrinsic
cotangent field, and an intrinsic symmetric covariant two-tensor field.  Their coordinate
coefficients are measurable patchwise and the actual intrinsic fields have those readings
almost everywhere.  On every selected chart the actual frame readings are required to be the
compact-local first and second weak derivatives of the scalar representative.

The three weighted slots use the scalar, cotangent, and Hilbert--Schmidt tensor values.  The
resulting pre-carrier is seminormed because representatives are not quotiented by almost-everywhere
equality; its uniform completion performs the separated quotient.  No density or surjectivity
statement is included.
-/

open Bundle Manifold Set MeasureTheory
open scoped Manifold ENNReal Topology

noncomputable section

namespace SteklovLean.GenuineWeakW22

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

open SteklovLean.ChartLocalH2
open SteklovLean.SecondOrderPre
open SteklovLean.WeakCotangentGluing
open SteklovLean.WeakCotangentTransition
open SteklovLean.WeakDeriv
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ClosableManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- A fixed countable atlas interface for weak bundle representatives.  The patches are genuine
measurable subsets of their selected chart sources and cover the whole manifold. -/
structure WeakW22Atlas where
  centres : ℕ → M
  patch : ℕ → Set M
  patch_measurable : ∀ n, MeasurableSet (patch n)
  patch_subset_source : ∀ n, patch n ⊆ (extChartAt I (centres n)).source
  cover : ∀ p, ∃ n, p ∈ patch n


namespace WeakW22Raw


end WeakW22Raw


/-! ## The genuine weak carrier and its graph seminorm -/


namespace GenuineWeakW22T


end GenuineWeakW22T


end SteklovLean.GenuineWeakW22

section AxiomCheck


end AxiomCheck
