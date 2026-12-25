module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.ImmersionCoordinates
public import SteklovLean.RegularEndGraph

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionMinimalCoordinates
end SteklovLean.ImmersionMinimalCoordinates
namespace SteklovLean.Interval
end SteklovLean.Interval
namespace SteklovLean.RegularEndClosedTail
end SteklovLean.RegularEndClosedTail
namespace SteklovLean.RegularEndCompactCore
end SteklovLean.RegularEndCompactCore
namespace SteklovLean.RegularEndHorizontalClosedForm
end SteklovLean.RegularEndHorizontalClosedForm
namespace SteklovLean.RegularEndHorizontalCover
end SteklovLean.RegularEndHorizontalCover
namespace SteklovLean.RegularEndHorizontalFlux
end SteklovLean.RegularEndHorizontalFlux
namespace SteklovLean.RegularEndPolarFlux
end SteklovLean.RegularEndPolarFlux
namespace SteklovLean.RegularEndSectionConormal
end SteklovLean.RegularEndSectionConormal
namespace SteklovLean.RegularEndSectionCurve
end SteklovLean.RegularEndSectionCurve
namespace SteklovLean.RegularEndSectionLength
end SteklovLean.RegularEndSectionLength
namespace SteklovLean.RegularEndTangentFrame
end SteklovLean.RegularEndTangentFrame

@[expose] public section

/-! # Zero period and a constructed horizontal conjugate on the original end cover

The exact angular reading is the physical conormal derivative times the
original section speed. Its full integral tends to zero by the previously
proved geometric flux decay. Original minimality makes the covering form
closed, so the whole-cover primitive is periodic and every physical period
is exactly zero. Neither closedness nor a primitive is an end-data input.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology Interval
namespace SteklovLean.RegularEndHorizontalPeriod
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndGraph RegularEndCompactCore
open RegularEndHorizontalClosedForm RegularEndHorizontalCover RegularEndHorizontalFlux
open RegularEndTangentFrame RegularEndSectionConormal RegularEndSectionCurve
open RegularEndSectionLength RegularEndPolarFlux RegularEndClosedTail

/-- The first horizontal linear coordinate in the end's own ambient frame. -/
def firstHorizontal : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  (polarCoordinateOrthonormalBasis.toBasis.coord 0).toContinuousLinearMap


variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

section TwiceSmooth
variable [IsManifold I 2 M]


variable [MeasurableSpace M] [BorelSpace M] [T2Space M]


end TwiceSmooth

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [IsManifold I ∞ M]


end SteklovLean.RegularEndHorizontalPeriod


