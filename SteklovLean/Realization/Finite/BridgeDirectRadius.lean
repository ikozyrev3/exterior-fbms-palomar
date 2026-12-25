module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- A quadratic logarithmic modulus in a coordinate is controlled by the
same modulus at any larger radius. -/
theorem quadratic_log_coordinate_le_radius (q R : ℝ)
    (hq : 0 ≤ q) (hqR : q ≤ R) (hR : R ≤ 1) :
    q^2 * (1 + Real.log (2/q)) ≤ R^2 * (2 + Real.log (2/R)) := by
  by_cases hq0 : q = 0
  · simp [hq0]
    have hRp : 0 ≤ R := le_trans hq hqR
    have hlog : 0 ≤ Real.log (2/R) := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · apply Real.log_nonneg
        apply (le_div_iff₀ (lt_of_le_of_ne hRp (Ne.symm hR0))).2
        linarith
    positivity
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hRp : 0 < R := lt_of_lt_of_le hqp hqR
    have hlog : 0 ≤ Real.log (2/R) := by
      apply Real.log_nonneg
      apply (le_div_iff₀ hRp).2
      linarith
    have hdiv : 1 ≤ R/q := (le_div_iff₀ hqp).2 (by simpa using hqR)
    have hlogdiv := Real.log_le_sub_one_of_pos (div_pos hRp hqp)
    have hlogeq : Real.log (2/q) = Real.log (2/R) + Real.log (R/q) := by
      rw [Real.log_div (by norm_num) hq0, Real.log_div (by norm_num) hRp.ne', Real.log_div hRp.ne' hq0]
      ring
    have hterm : q^2 * Real.log (R/q) ≤ R^2 := by
      have hh := mul_le_mul_of_nonneg_left hlogdiv (sq_nonneg q)
      have hqRmul : q*R ≤ R^2 := by nlinarith [mul_nonneg hRp.le (sub_nonneg.mpr hqR)]
      have hid : q^2 * (R/q-1) = q*R-q^2 := by field_simp
      rw [hid] at hh
      nlinarith
    have hsq : q^2 ≤ R^2 := (sq_le_sq₀ hq hRp.le).2 hqR
    have hh := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 1 + Real.log (2/R) by linarith)
    rw [hlogeq]
    nlinarith


end SteklovLean.Realization.Finite.BridgeScale


