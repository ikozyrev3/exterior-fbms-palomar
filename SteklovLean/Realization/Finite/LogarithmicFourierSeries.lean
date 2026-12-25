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
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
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

@[expose] public section

/-! Exact leading logarithmic Fourier sums on the open unit disk.
The undamped boundary series and angular quotient are retained separately. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function
namespace SteklovLean.Realization.Finite

/-- The actual complex logarithmic expression underlying the leading
source Fourier kernel, with positive radial damping h. -/
def dampedLogKernel (h φ : ℝ) : ℝ :=
  Real.log ‖1 - (Real.exp (-h) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖

theorem complex_radial_phase_pow_re (r φ : ℝ) (n : ℕ) :
    (((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ n).re =
      r ^ n * Real.cos ((n : ℝ) * φ) := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have he : (n : ℂ) * ((φ : ℂ) * Complex.I) = (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- This is an actual HasSum identity, not a definition of the logarithm
by a series. The sign is the one in the source pole expansions. -/
theorem hasSum_negative_radial_cosine_log {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    HasSum (fun k : ℕ => -(r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) /
      ((k + 1 : ℕ) : ℝ)))
      (Real.log ‖1 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    rw [show z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) from rfl,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have h := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hz)).neg
  have hterm (k : ℕ) : -((z ^ (k + 1) / (k + 1 : ℂ)).re) =
      -(r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [show (k + 1 : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, complex_radial_phase_pow_re]
  have hval : -(-Complex.log (1 - z)).re = Real.log ‖1 - z‖ := by
    rw [Complex.neg_re, neg_neg, Complex.log_re]
  rw [hval] at h
  rw [funext hterm] at h
  exact h

/-- Exact sum of the radially damped leading source series. -/
theorem hasSum_dampedCosine_log {h : ℝ} (hh : 0 < h) (φ : ℝ) :
    HasSum (fun k : ℕ => -Real.exp (-((k + 1 : ℕ) : ℝ) * h) *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ)) (dampedLogKernel h φ) := by
  have he := hasSum_negative_radial_cosine_log (Real.exp_pos (-h)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)) φ
  have hterm (k : ℕ) : -(Real.exp (-h) ^ (k + 1) *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ)) =
      -Real.exp (-((k + 1 : ℕ) : ℝ) * h) *
      Real.cos (((k + 1 : ℕ) : ℝ) * φ) / ((k + 1 : ℕ) : ℝ) := by
    have hexp : Real.exp (-h) ^ (k + 1) = Real.exp (-((k + 1 : ℕ) : ℝ) * h) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    ring
  rw [funext hterm] at he
  exact he

theorem dampedLogKernel_argument_ne_zero {h : ℝ} (hh : 0 < h) (φ : ℝ) :
    (1 : ℂ) - (Real.exp (-h) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := by
  have hn : ‖(Real.exp (-h) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  intro he
  have hz := (sub_eq_zero.mp he).symm
  rw [hz, norm_one] at hn
  exact (lt_irrefl 1) hn

theorem dampedLogKernel_continuousOn :
    ContinuousOn (fun x : ℝ × ℝ => dampedLogKernel x.1 x.2) {x : ℝ × ℝ | 0 < x.1} := by
  intro x hx
  have hz : Continuous (fun y : ℝ × ℝ => (1 : ℂ) - (Real.exp (-y.1) : ℂ) *
      Complex.exp ((y.2 : ℂ) * Complex.I)) := by fun_prop
  have hne := norm_ne_zero_iff.mpr (dampedLogKernel_argument_ne_zero hx x.2)
  have hlog : ContinuousAt Real.log
      ‖(1 : ℂ) - (Real.exp (-x.1) : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)‖ :=
    Real.continuousAt_log hne
  have hfinal : ContinuousAt (fun y : ℝ × ℝ => Real.log
      ‖(1 : ℂ) - (Real.exp (-y.1) : ℂ) * Complex.exp ((y.2 : ℂ) * Complex.I)‖) x :=
    hlog.comp (f := fun y : ℝ × ℝ =>
      ‖(1 : ℂ) - (Real.exp (-y.1) : ℂ) * Complex.exp ((y.2 : ℂ) * Complex.I)‖)
      (x := x) hz.norm.continuousAt
  exact hfinal.continuousWithinAt


end SteklovLean.Realization.Finite


