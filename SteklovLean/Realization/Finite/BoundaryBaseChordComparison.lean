module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.VariableShiftBounds

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- A vector-valued C² map has a quadratic first-order Taylor remainder. -/
theorem vector_chart_quadratic_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {x : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (fun y => f y - f x - fderiv ℝ f x (y-x)) =O[𝓝 x] (fun y => ‖y-x‖^2) := by
  obtain ⟨K,S,hS,hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (hf.eventually (by norm_num)))
  apply IsBigO.of_bound (K : ℝ)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hd (z) (hz : z ∈ Metric.ball x r) : DifferentiableAt ℝ f z := by
    have hz' : ContDiffAt ℝ 2 f z := (hball hz).2
    exact hz'.differentiableAt (by norm_num)
  have hh (z) (hz : z ∈ Metric.ball x r) (w) (hw : w ∈ Metric.ball x r) :
      ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ (K : ℝ)*‖z-w‖ := by
    simpa only [dist_eq_norm] using hK.dist_le_mul z (hball hz).1 w (hball hw).1
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖y-x‖)]
  exact convex_taylor_remainder_bound (convex_ball x r) f hd (by positivity) hh
    (Metric.mem_ball_self hr) hy


namespace BridgeScale


end BridgeScale

end SteklovLean.Realization.Finite


