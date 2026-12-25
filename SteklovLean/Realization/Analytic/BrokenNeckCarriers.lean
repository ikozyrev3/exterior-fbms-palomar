module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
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
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Realization.Analytic.NeckHalfC2HeightTrace
public import SteklovLean.Realization.Analytic.NeckHalfSourceExtension

@[expose] public section

/-!
# Actual full and half neck factors in the broken carriers

The full neck height is the complete compatible C²,α jet on the closed
cylinder. A free-boundary half neck is represented by its even angular
reflection subspace, which is complete and has genuine half-Neumann traces.
The article's physical scaled height and source sizes are the suprema over
the actual catenoid patches. The source sizes are equivalent to the global
source norms; for heights this file records the proved upper estimate only.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

/-- Full-neck height factor: the complete compatible C²,α jet on its actual
closed cylinder. -/
abbrev ArticleBrokenFullNeckHeight {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :=
  NeckC2HolderJet hS α

/-- Half-neck height factor represented by the angularly reflection-invariant
full-cylinder jet. The fixed-point condition enforces the article's Neumann
condition on both free sides. -/
abbrev ArticleBrokenHalfNeckHeight {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :=
  neckAngularInvariantJetSubmodule hS α


/-- Full neck source factor with its actual physical scaled patch size. -/
abbrev ArticleBrokenFullNeckSource (S : ℝ) (α : ℝ≥0) := AngularSource S α


/-- Half neck source factor on the actual half-cylinder, retaining the
free-boundary sides in its domain. -/
abbrev ArticleBrokenHalfNeckSource (S : ℝ) (α : ℝ≥0) := HalfAngularSource S α


/-! The article permits a mix of full and free-boundary half necks. Keeping
these two finite index families explicit gives the exact product carrier,
without identifying the half-neck domain with the full cylinder. -/


end Steklov.Realization.Analytic.Neck


