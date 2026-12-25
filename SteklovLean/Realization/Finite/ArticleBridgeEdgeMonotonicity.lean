module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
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
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Exact height derivative identities for the two literal boundary edges of
the article half bridge.  These retain the actual middle graph and expose
which graph derivative controls longitudinal injectivity. -/

noncomputable section
namespace SteklovLean.Realization.Finite


/-- A derivative bound for the actual two hyperbolic factors in the edge
correction; the denominator is the positive actual `cosh σ`. -/
theorem articleHalfBridge_deriv_sinh_div_cosh_sq (σ : ℝ) :
    deriv (fun s : ℝ => Real.sinh s / Real.cosh s ^ 2) σ =
      (Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3 := by
  change deriv (Real.sinh / (Real.cosh ^ 2)) σ = _
  rw [deriv_div Real.differentiableAt_sinh
    (Real.differentiableAt_cosh.pow 2)
    (pow_ne_zero 2 (Real.cosh_pos σ).ne'), Real.deriv_sinh,
    deriv_pow Real.differentiableAt_cosh 2, Real.deriv_cosh]
  rw [Pi.pow_apply]
  field_simp [(Real.cosh_pos σ).ne']
  ring


/-- The rational hyperbolic factor in the correction derivative is uniformly
bounded using the actual identity `cosh² - sinh² = 1`. -/
theorem articleHalfBridge_sinh_cosh_ratio_deriv_abs_le (σ : ℝ) :
    |(Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2) / Real.cosh σ ^ 3| ≤ 3 := by
  have hc : 1 ≤ Real.cosh σ := Real.one_le_cosh σ
  have hnum :
      |Real.cosh σ ^ 2 - 2 * Real.sinh σ ^ 2| ≤ 3 * Real.cosh σ ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [Real.cosh_sq_sub_sinh_sq σ,
      sq_nonneg (Real.sinh σ)]
  have hden : 0 < Real.cosh σ ^ 3 := pow_pos (Real.cosh_pos σ) 3
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  have hscale : 3 * Real.cosh σ ^ 2 ≤ 3 * Real.cosh σ ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.cosh σ)) (sub_nonneg.mpr hc)]
  exact le_trans hnum hscale


end SteklovLean.Realization.Finite

/-! Standard-axiom checks for the exact identities and criteria. -/


/-! Standard-axiom checks for the explicit source correction profiles and
the curvature-controlled versions of the edge embeddings. -/


