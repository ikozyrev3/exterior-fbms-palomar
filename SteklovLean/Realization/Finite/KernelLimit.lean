module

public import SteklovLean.Realization.Finite.BoundaryIndependentAngles

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- The second source error in its ACTUAL moving coordinates, at every order.
Strict far-tail membership is proved along with the compact-uniform rate. -/
theorem selfForceR1_critical_offset_compact_bound (m : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ K,
      Real.artanh (realizationCriticalParameter d) + 1 < realizationCriticalHeight d + x ∧
      |iteratedDeriv m (fun u : ℝ => selfForceR1 (realizationCriticalParameter d)
        (realizationCriticalHeight d + u)) x| ≤ C*(1+realizationCriticalHeight d)*d^(20 : ℕ) := by
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_abs.continuousOn
  obtain ⟨C,hC,hbound⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound m
  refine ⟨C*(1+max M 0)*Real.exp (2*max M 0), by positivity, ?_⟩
  filter_upwards [hbound (max M 0) (le_max_right _ _)] with d hd
  intro x hx
  have hxb : |x| ≤ max M 0 := (hM (mem_image_of_mem abs hx)).trans (le_max_left _ _)
  have he := congrFun (iteratedDeriv_comp_const_add m
    (selfForceR1 (realizationCriticalParameter d)) (realizationCriticalHeight d)) x
  exact ⟨(hd x hxb).1,(congrArg abs he).le.trans (hd x hxb).2⟩

attribute [local irreducible] interiorCylinderTwoAnglePullback boundaryCylinderTwoAnglePullback
  interiorBoundaryTwoAnglePullback fourCoordinateMixedDerivative boundaryThreeCoordinateDerivative


end SteklovLean.Realization.Finite


