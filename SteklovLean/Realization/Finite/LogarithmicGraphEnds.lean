module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic

@[expose] public section

/-! The literal height asymptotics of a regular multiplicity-one graph end.
No differentiated remainder estimates are added to the source O(r^-1)
condition. Limits hold along EVERY path escaping in the planar radius. -/
noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

variable {E : Type*} [SeminormedAddCommGroup E]

def logarithmicHeightRemainder (f : E → ℝ) (μ ζ : ℝ) (x : E) : ℝ :=
  f x - (μ * Real.log ‖x‖ + ζ)

/-- Uniform literal O(r^-1), outside a fixed disk. Constants and threshold
are chosen once, outside the quantifier over planar points. -/
def LogarithmicHeightExpansion (f : E → ℝ) (μ ζ : ℝ) : Prop :=
  ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ x : E, R ≤ ‖x‖ →
    |logarithmicHeightRemainder f μ ζ x| ≤ C / ‖x‖

variable {f : E → ℝ} {μ ζ : ℝ} {α : Type*} {l : Filter α} {x : α → E}


end SteklovLean.Realization.Finite


