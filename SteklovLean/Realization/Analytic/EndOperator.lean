module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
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
public import Mathlib.Geometry.Manifold.Algebra.Structures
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
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.JetCalculus

@[expose] public section

/-! **prop:operator, the ends.** On the unit patch at `t₀` the local scale is `λ = e^{t₀}` and the height jets are `O(τ (1+t₀)^p)`. The operators differ by
`C τ (1+t₀)^p e^{-t₀}`, which stays `O(τ)` after multiplication by the weight `e^{δ t₀}`, `δ < 1`. The coefficients are compared as maps on all of `C^{2,α}`, so
the action on a constant end value is included. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets

/-- `(1+t)^p e^{-(1-δ)t}` is bounded on `t ≥ 0`. -/
theorem weight_bound (p : ℕ) {δ : ℝ} (hδ : δ < 1) : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ p * Real.exp (-t) * Real.exp (δ * t) ≤ B := by
  have hs : 0 < 1 - δ := by linarith
  refine ⟨p.factorial * ((1 - δ)⁻¹) ^ p * Real.exp (1 - δ), by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp ((1 - δ) * (1 + t)) (by positivity) p
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have e : Real.exp (-t) * Real.exp (δ * t) = Real.exp (1 - δ) * Real.exp (-((1 - δ) * (1 + t))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : (1 + t) ^ p ≤ ((1 - δ)⁻¹) ^ p * (Real.exp ((1 - δ) * (1 + t)) * p.factorial) := by
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]; exact h
  calc (1 + t) ^ p * Real.exp (-t) * Real.exp (δ * t) = (1 + t) ^ p * (Real.exp (1 - δ) * Real.exp (-((1 - δ) * (1 + t)))) := by rw [mul_assoc, e]
    _ ≤ ((1 - δ)⁻¹) ^ p * (Real.exp ((1 - δ) * (1 + t)) * p.factorial) * (Real.exp (1 - δ) * Real.exp (-((1 - δ) * (1 + t)))) := by gcongr
    _ = p.factorial * ((1 - δ)⁻¹) ^ p * Real.exp (1 - δ) * (Real.exp ((1 - δ) * (1 + t)) * Real.exp (-((1 - δ) * (1 + t)))) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem HB.const_mul {D : Set (ℝ × ℝ)} {k : ℝ × ℝ → ℝ × ℝ → ℝ} {B : ℝ} {f : ℝ × ℝ → ℝ} (hf : HB D k B f) {a : ℝ} (ha : 0 ≤ a) :
    HB D k (a * B) fun x => a * f x :=
  ⟨fun x hx => by rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (hf.bound x hx) ha, fun x hx y hy => by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha, mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.incr x hx y hy) ha⟩


end Steklov.Realization.Analytic.Jets
