module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import SteklovLean.RegularEndGraph

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.RegularEndHorizontalClosedForm
end SteklovLean.RegularEndHorizontalClosedForm
namespace SteklovLean.RegularEndHorizontalPeriod
end SteklovLean.RegularEndHorizontalPeriod

@[expose] public section

/-! # The exact graph metric of the constructed horizontal coordinate pair

The coordinate pair takes values in the actual Euclidean WithLp plane.
Its ordinary differential pulls the Euclidean metric back to a positive
multiple of the original graph metric. All coefficients are the true first
derivatives of the exterior height, and the signed Jacobian is positive.
-/
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace BigOperators
namespace SteklovLean.HorizontalConjugateMetric
open RegularEndGraph RegularEndHorizontalPeriod RegularEndHorizontalClosedForm

/-- The original second horizontal Cartesian coordinate functional. -/
def secondHorizontal : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  (polarCoordinateOrthonormalBasis.toBasis.coord 1).toContinuousLinearMap


end SteklovLean.HorizontalConjugateMetric


