module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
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
public import SteklovLean.ImmersionCoordinates

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.RegularEndCartesianRestriction
end SteklovLean.RegularEndCartesianRestriction
namespace SteklovLean.RegularEndCompactCore
end SteklovLean.RegularEndCompactCore
namespace SteklovLean.RegularEndGraph
end SteklovLean.RegularEndGraph
namespace SteklovLean.RegularEndSmoothParametrization
end SteklovLean.RegularEndSmoothParametrization

@[expose] public section

/-! # Constructing the original R3 graph-end carrier from the article's hypotheses

The source records the actual graph identification after an affine Euclidean
isometry, exterior smoothness and bounded gradient of the height, and the
article's differentiated remainder estimate. Coordinate derivatives are
written as the genuine iterated Fréchet derivative applied to ordered words
in the standard Cartesian orthonormal basis. Each word has its own eventual
constant and radius. Neither a common remainder threshold nor differential
properties of the graph chart are supplied.
-/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace SteklovLean.RegularEndArticleCarrier
open ImmersionCoordinates RegularEndGraph RegularEndSmoothParametrization
open RegularEndCompactCore RegularEndCartesianRestriction

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  (F : C2Immersion (M := M) I)


variable {F}


end SteklovLean.RegularEndArticleCarrier


