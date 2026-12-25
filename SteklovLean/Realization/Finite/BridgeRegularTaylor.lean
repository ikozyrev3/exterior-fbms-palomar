module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Finite.VariableShiftBounds

@[expose] public section

noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- A twice continuously differentiable field has a quadratic first-order
Taylor remainder in the original chart coordinates. -/
theorem chart_quadratic_taylor {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    (fun y => f y - f x - fderiv ℝ f x (y-x)) =O[𝓝 x] (fun y => ‖y-x‖^2) := by
  obtain ⟨K,S,hS,hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (hf.eventually (by norm_num)))
  apply Asymptotics.IsBigO.of_bound (K : ℝ)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hyS := hball hy
  have hxS := hball (Metric.mem_ball_self hr)
  have hd (z) (hz : z ∈ Metric.ball x r) : DifferentiableAt ℝ f z := by
    have hz' : ContDiffAt ℝ 2 f z := (hball hz).2
    exact hz'.differentiableAt (by norm_num)
  have hh (z) (hz : z ∈ Metric.ball x r) (w) (hw : w ∈ Metric.ball x r) :
      ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ (K : ℝ)*‖z-w‖ := by
    simpa only [dist_eq_norm] using hK.dist_le_mul z (hball hz).1 w (hball hw).1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖y-x‖ ^ 2)]
  simpa only [Real.norm_eq_abs] using
    convex_taylor_remainder_bound (convex_ball x r) f hd (by positivity) hh
      (Metric.mem_ball_self hr) hy


end SteklovLean.Realization.Finite.BridgeScale


