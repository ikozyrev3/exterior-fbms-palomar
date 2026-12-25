module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! Positive-exponent real Holder bounds imply actual continuity. -/
namespace Steklov.Realization.Analytic.Holder

theorem continuous_of_abs_sub_le_rpow {X : Type*} [MetricSpace X] {f : X → ℝ} {α C : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C)
    (hf : ∀ x y, |f x-f y| ≤ C*dist x y^α) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous (fun y : X => C*dist y x^α) :=
    continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (continuous_id.dist continuous_const))
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hb := hd hy
  have hn : 0 ≤ C*dist y x^α := mul_nonneg hC (Real.rpow_nonneg dist_nonneg α)
  have he : C*dist y x^α < ε := by
    simpa only [dist_self,Real.zero_rpow (ne_of_gt hα),mul_zero,Real.dist_eq,sub_zero,abs_of_nonneg hn] using hb
  exact (hf y x).trans_lt he

end Steklov.Realization.Analytic.Holder
