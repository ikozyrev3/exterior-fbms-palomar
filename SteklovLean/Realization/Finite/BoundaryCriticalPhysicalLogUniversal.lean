module

public import SteklovLean.Realization.Finite.BoundaryCriticalHeightUniform

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The sharp native-to-physical logarithmic-radius comparison holds for
ANY actual local preimage with the quantitative radius bound. In particular
it is independent of which local inverse construction was used. -/
theorem criticalBranch_physical_logRadius_any_preimage :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      ∀ (φ : Real.Angle) (x w : ℝ × ℝ), x ∈ Metric.closedBall 0 δ → x ≠ 0 →
        nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal w = x →
        ‖w‖ ≤ 4*‖x‖ →
        |Real.log (physicalRadiusFlatDisplacement x) -
          Real.log (physicalRadiusFlatDisplacement w) -
          Real.log (realizationCriticalParameter d)| ≤ C*‖x‖^2 := by
  obtain ⟨r,δ₀,B,hr,hδ₀,hB,hW⟩ := criticalBranch_native_physical_logRadius_uniform_quadratic 0
  obtain ⟨ε,η,hε,hη,hinj⟩ := criticalBranch_nativeBoundary_uniform_image
  let δ := min δ₀ (ε/8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδε : δ ≤ ε/8 := min_le_right _ _
  refine ⟨δ,B,hδ,hB,?_⟩
  intro d hd hdhalf φ x w hx hxne hw hwbound
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  have h := hW d hd hdhalf φ x ((Metric.closedBall_subset_closedBall hδ₀') hx) hxne
  change H (W x) = x ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧
    (0 < (W x).1 ↔ 0 < x.1) ∧ ContDiffAt ℝ (0:ℕ) W x ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ B*‖x‖^2 ∧
    (∀ j ≤ (0:ℕ), ‖iteratedFDeriv ℝ j W x‖ ≤ B) ∧
    |Real.log (physicalRadiusFlatDisplacement x) -
      Real.log (physicalRadiusFlatDisplacement (W x)) - Real.log c| ≤ B*‖x‖^2 at h
  have hxnorm : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have hwsmall : w ∈ Metric.ball (0:ℝ × ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right]
    nlinarith
  have hWsmall : W x ∈ Metric.ball (0:ℝ × ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right]
    nlinarith [h.2.2.2.2.1]
  have heq : w = W x := (hinj d hd hdhalf φ).1 hwsmall hWsmall (hw.trans h.1.symm)
  rw [heq]
  exact h.2.2.2.2.2.2.2


end SteklovLean.Realization.Finite
