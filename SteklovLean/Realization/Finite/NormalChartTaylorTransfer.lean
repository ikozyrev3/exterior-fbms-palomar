module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! Transfer of the exact normal-flow time error into chart coordinates. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite


/-- Uniform first and second derivative bounds for the actual inverse chart
on a fixed closed neighborhood of the north axis. -/
theorem sphereChartInverse_uniform_derivatives :
    ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧
      (∀ x ∈ Metric.closedBall sphereChartXAxis (1/4 : ℝ),
        ‖fderiv ℝ sphereChartInverse x‖ ≤ L) ∧
      (∀ x ∈ Metric.closedBall sphereChartXAxis (1/4 : ℝ),
       ∀ y ∈ Metric.closedBall sphereChartXAxis (1/4 : ℝ),
        ‖fderiv ℝ sphereChartInverse x - fderiv ℝ sphereChartInverse y‖ ≤ H * ‖x-y‖) ∧
      (∀ x ∈ Metric.closedBall sphereChartXAxis (1/4 : ℝ),
        DifferentiableAt ℝ sphereChartInverse x) := by
  let T := Metric.closedBall sphereChartXAxis (1/4 : ℝ)
  have hc : IsCompact T := isCompact_closedBall _ _
  have hs (x) (hx : x ∈ T) : ContDiffAt ℝ ∞ sphereChartInverse x := by
    have hh : ‖x - sphereChartXAxis‖ < 1/2 := by
      have : ‖x - sphereChartXAxis‖ ≤ 1/4 := by
        simpa [T, Metric.mem_closedBall, dist_eq_norm] using hx
      linarith
    have haxis : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
    have hn : x + sphereChartXAxis ≠ 0 := by
      intro he
      have he' : x = -sphereChartXAxis := eq_neg_of_add_eq_zero_left he
      rw [he', show -sphereChartXAxis - sphereChartXAxis =
        (-2 : ℝ) • sphereChartXAxis by module, norm_smul, haxis] at hh
      norm_num at hh
    exact (sphereChartInverse_contDiffAt_of_not_southPole x hn).of_le (by simp)
  have hd (x) (hx : x ∈ T) : ContDiffAt ℝ ∞ (fderiv ℝ sphereChartInverse) x :=
    (hs x hx).fderiv_right (by simp)
  have hL : ContinuousOn (fun x => ‖fderiv ℝ sphereChartInverse x‖) T := by
    intro x hx
    exact ((hs x hx).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  have hH : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ sphereChartInverse) x‖) T := by
    intro x hx
    exact ((hd x hx).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨L,hL⟩ := hc.bddAbove_image hL
  obtain ⟨H,hH⟩ := hc.bddAbove_image hH
  refine ⟨max 0 L,max 0 H,le_max_left _ _,le_max_left _ _,?_,?_,?_⟩
  · intro x hx
    exact (hL ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  · intro x hx y hy
    exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd z hz).differentiableAt (by simp))
      (fun z hz => (hH ⟨z,hz,rfl⟩).trans (le_max_right _ _)) hy hx
  · intro x hx
    exact (hs x hx).differentiableAt (by simp)


end SteklovLean.Realization.Finite
