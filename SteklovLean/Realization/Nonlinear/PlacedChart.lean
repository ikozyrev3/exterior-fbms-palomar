module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.ChartJacobi

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite
end SteklovLean.Realization.Finite
namespace SteklovLean.Realization.Finite.FreeBoundary
end SteklovLean.Realization.Finite.FreeBoundary

@[expose] public section

/-! **The operator of a placed surface**, for lem:nonlinear. The linear estimate writes the operator of a neck `P + Q Y` with the chart `Y` and the factor `Ω(P + Q Y)`; the remainder here is written with the chart `P + Q Y`.
The two operators agree, for every isometry `Q`, orientation reversing ones included: `conjJacobi` depends on the chart only through scalar products of its derivatives (`conjJacobi_of_dot`). -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false

/-- `trip i * trip j` is a Gram determinant. -/
theorem trip_mul (a : Entry → ℝ) (i j : Fin 5) : trip a i * trip a j =
    dot a i j * (dot a 0 0 * dot a 1 1 - dot a 0 1 * dot a 0 1) - dot a i 0 * (dot a j 0 * dot a 1 1 - dot a 0 1 * dot a j 1) + dot a i 1 * (dot a j 0 * dot a 0 1 - dot a 0 0 * dot a j 1) := by
  simp only [trip, dot]; ring

theorem conjJacobi_of_dot {a b : Entry → ℝ} (hd : ∀ i j, dot a i j = dot b i j) (hr : ∀ m, a (.inr m) = b (.inr m)) (u : Fin 6 → ℝ) : conjJacobi a u = conjJacobi b u := by
  have g : gdet a = gdet b := by simp only [gdet, hd]
  have e1 : i11 a = i11 b := by simp only [i11, hd, g]
  have e2 : i12 a = i12 b := by simp only [i12, hd, g]
  have e3 : i22 a = i22 b := by simp only [i22, hd, g]
  have s (i j : Fin 5) : sff a i * sff a j = sff b i * sff b j := by
    have t : trip a i * trip a j = trip b i * trip b j := by rw [trip_mul, trip_mul]; simp only [hd]
    have (a : Entry → ℝ) : sff a i * sff a j = trip a i * trip a j * ((Real.sqrt (gdet a))⁻¹ * (Real.sqrt (gdet a))⁻¹) := by simp only [sff]; ring
    rw [this, this, t, g]
  have n (a : Entry → ℝ) : normA a = i11 a * i11 a * (sff a 2 * sff a 2) + 2 * (i11 a * i12 a) * (sff a 2 * sff a 3) + i12 a * i12 a * (sff a 3 * sff a 3) +
      2 * (i11 a * i12 a * (sff a 3 * sff a 2) + i11 a * i22 a * (sff a 3 * sff a 3) + i12 a * i12 a * (sff a 4 * sff a 2) + i12 a * i22 a * (sff a 4 * sff a 3)) +
      (i12 a * i12 a * (sff a 3 * sff a 3) + 2 * (i12 a * i22 a) * (sff a 3 * sff a 4) + i22 a * i22 a * (sff a 4 * sff a 4)) := by simp only [normA]; ring
  have eN : normA a = normA b := by rw [n a, n b]; simp only [e1, e2, e3, s]
  have c1 (i) : chr1 a i = chr1 b i := by simp only [chr1, e1, e2, hd]
  have c2 (i) : chr2 a i = chr2 b i := by simp only [chr2, e2, e3, hd]
  have r : recip a = recip b := by simp only [recip, hr]
  simp only [conjJacobi, Jets.jacobi, hr, r, e1, e2, e3, eN, c1, c2]


end Steklov.Realization.Nonlinear
