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

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ClosableManifold
end SteklovLean.ClosableManifold
namespace SteklovLean.CoordinateWeakD1
end SteklovLean.CoordinateWeakD1
namespace SteklovLean.GenuineWeakW22
end SteklovLean.GenuineWeakW22
namespace SteklovLean.InvariantWeakW22
end SteklovLean.InvariantWeakW22

@[expose] public section

/-!
# Full chart covers and almost-everywhere interior covers

The manifold boundary is null for the repository's Riemannian measure and for
every density used to weight that measure. A countable cover by full chart sources
therefore yields an almost-everywhere cover by honest open Euclidean chart parts.
Full chart sources retain every physical boundary point. No boundaryless-manifold
assumption or all-points interior cover is made.

These results supply the atlas/measure part of the weak-carrier repair. They do
not construct a Sobolev trace, identify a completion, or assert that a weak
identity tested in an open interior automatically extends to boundary-touching
test supports.
-/

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace SteklovLean.BoundaryInteriorAtlas

open ClosableManifold GenuineWeakW22 InvariantWeakW22 CoordinateWeakD1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]


section WeightedMeasure

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)


end WeightedMeasure

/-- A genuine countable chart-source cover of every point, including boundary
points. Existence below uses only second countability and nonemptiness. -/
structure CountableChartCover where
  centres : ℕ → M
  cover : ∀ p, ∃ n, p ∈ (extChartAt I (centres n)).source


namespace CountableChartCover

variable (C : CountableChartCover (M := M) I)


section WeightedMeasure

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)


end WeightedMeasure

end CountableChartCover

section ConstructedCover

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)


end ConstructedCover


end SteklovLean.BoundaryInteriorAtlas
