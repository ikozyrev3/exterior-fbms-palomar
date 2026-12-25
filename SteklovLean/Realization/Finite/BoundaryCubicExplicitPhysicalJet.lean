module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.NativeFiniteBoundaryQuadratic

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The radial coefficient used in the original cubic pole expansion is
the genuine first within-gradient of the full cubic series at the pole. -/
theorem boundaryPoleCubicSeries_center_hasFDerivWithinAt {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) :
    HasFDerivWithinAt (fun q : ℝ × ℝ => boundaryPoleCubicSeries c q.1 q.2)
      ((∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      {q : ℝ × ℝ | 0 ≤ q.1} 0 := by
  obtain ⟨C,hC,hbound⟩ := boundaryPoleCubicSeries_halfDisk_quadratic_log
  let D : ℝ := ∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k
  have hO : (fun q : ℝ × ℝ => boundaryPoleCubicSeries c q.1 q.2-
      boundaryPoleCubicSeries c 0 0-D*q.1-(0:ℝ)*q.2)
      =O[𝓝[{q : ℝ × ℝ | 0 ≤ q.1}] (0,0)] (fun q => (1+|Real.log ‖q‖|)*‖q‖^2) := by
    apply Asymptotics.IsBigO.of_bound C
    have hsmall : ∀ᶠ q : ℝ × ℝ in 𝓝 (0:ℝ × ℝ), ‖q‖ ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1)] with q hq
      simpa [Metric.mem_closedBall,dist_zero_right] using hq
    filter_upwards [self_mem_nhdsWithin,hsmall.filter_mono nhdsWithin_le_nhds] with q hq hq1
    have hh := hbound c hc hc1 q hq hq1
    have hp : 0 ≤ (1+|Real.log ‖q‖|)*‖q‖^2 := by positivity
    simpa [D,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (show 0 ≤ 1+|Real.log ‖q‖| by positivity),mul_comm,mul_left_comm,mul_assoc] using hh
  have h := halfChart_hasFDerivWithinAt_of_quadratic_log hO
  simpa [D] using h


end SteklovLean.Realization.Finite
