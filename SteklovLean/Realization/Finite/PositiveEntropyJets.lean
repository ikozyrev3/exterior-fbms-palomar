module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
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
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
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

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Every genuine waist derivative of the entropy term is smooth on positive waists. -/
theorem positiveEntropy_iteratedDeriv_contDiffAt (n : ℕ) {w : ℝ} (hw : 0 < w) :
    ContDiffAt ℝ ∞ (iteratedDeriv n (fun z : ℝ => z * Real.log z)) w := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    convert!
      (contDiffAt_id.mul (contDiffAt_id.log hw.ne') :
        ContDiffAt ℝ ∞ (fun z : ℝ => z * Real.log z) w) using 1
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (m := ∞) (by simp)

/-- Compactness supplies actual bounds for all entropy jets; no jet bound is assumed. -/
theorem positiveEntropy_iteratedDeriv_compact_bound (n : ℕ) {K : Set ℝ}
    (hK : IsCompact K) (hpos : ∀ w ∈ K, 0 < w) :
    ∃ B : ℝ, 0 < B ∧ ∀ w ∈ K,
      |iteratedDeriv n (fun z : ℝ => z * Real.log z) w| ≤ B := by
  have hc : ContinuousOn (fun w : ℝ =>
      |iteratedDeriv n (fun z : ℝ => z * Real.log z) w|) K := by
    intro w hw
    exact (positiveEntropy_iteratedDeriv_contDiffAt n (hpos w hw)).continuousAt.abs.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro w hw
  exact (hB (mem_image_of_mem _ hw)).trans (by linarith [le_max_left B 0])

/-- All original weight derivatives of the scaled entropy correction satisfy
exactly the source error scale, uniformly on any compact positive waist carrier. -/
theorem positiveEntropy_scaled_allOrders_source_rate (n : ℕ) {K : Set ℝ}
    (hK : IsCompact K) (hpos : ∀ w ∈ K, 0 < w) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ w ∈ K,
      |iteratedDeriv n (fun z : ℝ => d * (z * Real.log z)) w| ≤
        B * d * Real.log (1/d) := by
  obtain ⟨B,hB,hbound⟩ := positiveEntropy_iteratedDeriv_compact_bound n hK hpos
  refine ⟨B,hB,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [self_mem_nhdsWithin,hlog] with d hd hL
  intro w hw
  have hdpos : 0 < d := hd
  rw [iteratedDeriv_const_mul_field,abs_mul,abs_of_pos hdpos]
  calc
    d * |iteratedDeriv n (fun z : ℝ => z * Real.log z) w| ≤ d * B :=
      mul_le_mul_of_nonneg_left (hbound w hw) hdpos.le
    _ ≤ B * d * Real.log (1/d) := by nlinarith [mul_pos hB hdpos]

end SteklovLean.Realization.Finite


