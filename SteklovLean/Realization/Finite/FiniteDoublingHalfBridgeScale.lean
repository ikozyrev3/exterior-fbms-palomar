module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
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
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! The exact finite-doubling family supplies the waist scale needed by the
local half-bridge chart estimate. The middle-graph estimate and horizontal
chart cutoff remain explicit geometric inputs. -/

noncomputable section
open Filter
open scoped Topology

namespace SteklovLean.Realization.Finite


/-- An exponentially small reciprocal-parameter scale absorbs every fixed
polynomial loss. The estimate is uniform in the finite parameter `d` near
zero; the exponent `N` and constants `γ`, `C` are fixed. -/
theorem exp_reciprocal_eventually_le_pow {γ C : ℝ} (N : ℕ)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, C * Real.exp ((-γ / 2) / d) ≤ d ^ N := by
  let q : ℝ := γ / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have harg : Tendsto (fun d : ℝ => q / d) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hq
        (tendsto_inv_nhdsGT_zero : Tendsto (fun d : ℝ => d⁻¹) (𝓝[>] 0) atTop)
  have hpoly : Tendsto (fun d : ℝ => (q / d) ^ N * Real.exp (-(q / d)))
      (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp harg
  have hscaled : Tendsto
      (fun d : ℝ => (C / q ^ N) * ((q / d) ^ N * Real.exp (-(q / d))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hpoly)
  have heqN : (fun d : ℝ => (C / q ^ N) *
      ((q / d) ^ N * Real.exp (-(q / d)))) =ᶠ[𝓝[>] 0]
      (fun d => (C * Real.exp ((-γ / 2) / d)) / d ^ N) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : d ≠ 0 := ne_of_gt hd
    have hq' : q ≠ 0 := ne_of_gt hq
    have hargEq : ((-γ / 2) / d) = -(q / d) := by
      dsimp [q]
      field_simp [hd']
    rw [hargEq]
    field_simp [hd', hq']
    calc
      (q / d) ^ N * d ^ N = (q ^ N / d ^ N) * d ^ N := by rw [div_pow]
      _ = q ^ N := div_mul_cancel₀ _ (pow_ne_zero N hd')
  have hratio : Tendsto
      (fun d : ℝ => (C * Real.exp ((-γ / 2) / d)) / d ^ N)
      (𝓝[>] 0) (𝓝 0) := hscaled.congr' heqN
  filter_upwards [hratio.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),
    self_mem_nhdsWithin] with d hlt hd
  have hpos : 0 < d := hd
  have hmul : C * Real.exp ((-γ / 2) / d) < 1 * d ^ N :=
    (div_lt_iff₀ (pow_pos hpos N)).mp hlt
  have hgoal : C * Real.exp ((-γ / 2) / d) < d ^ N := by
    simpa only [one_mul] using hmul
  exact le_of_lt hgoal


end SteklovLean.Realization.Finite


