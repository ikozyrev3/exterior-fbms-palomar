module

public import SteklovLean.Realization.Finite.BoundaryCriticalPhysicalLogUniversal

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Smooth squared-radius defect of the actual horizontal chart. -/
def horizontalRadiusDefect (c θ : ℝ) (w : ℝ × ℝ) : ℝ :=
  let x := nativeBoundaryHorizontal c θ w
  x.1^2+x.2^2-c^2*(w.1^2+w.2^2)

/-- The pointwise logarithmic comparison implies fourth-order vanishing
of a smooth function on the entire native disk, including the centre. -/
theorem criticalBranch_horizontalRadiusDefect_quartic :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
        |horizontalRadiusDefect (realizationCriticalParameter d) φ.toReal w| ≤ K*‖w‖^4 := by
  obtain ⟨δ,A,hδ,hA,hlog⟩ := criticalBranch_physical_logRadius_any_preimage
  obtain ⟨b,hb,hlin⟩ := criticalBranch_native_horizontal_linearization
  let ε := min b (min (δ/2) (min 1 (1/(8*A))))
  refine ⟨ε,64*A,by dsimp [ε]; positivity,by positivity,?_⟩
  intro d hd hdhalf φ w hw
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let x := H w
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hz : H 0 = 0 := by
    simp [H,nativeBoundaryHorizontal,articleHorizontalProjection,articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates,articleActualAnnulusChart_center hc0 hc1]
  have heq : horizontalRadiusDefect c φ.toReal w =
      physicalRadiusFlatDisplacement x ^ 2 - c^2 * physicalRadiusFlatDisplacement w ^ 2 := by
    rw [physicalRadiusFlatDisplacement_sq,physicalRadiusFlatDisplacement_sq]
    rfl
  rw [heq]
  by_cases hw0 : w = 0
  · simp [x,hw0,hz,physicalRadiusFlatDisplacement]
  obtain ⟨hwb,hwd,hw1,hwa⟩ := (show ‖w‖ < b ∧ ‖w‖ < δ/2 ∧ ‖w‖ < 1 ∧ ‖w‖ < 1/(8*A) by
    simpa only [ε,mem_ball,dist_zero_right,lt_min_iff] using hw)
  have hdiff : ‖x-c • w‖ ≤ 1/4*‖w‖ := by
    have hh := hlin d hd hdhalf φ 0 (mem_ball_self hb) w (by simpa [mem_ball] using hwb)
    change ‖H w-H 0-c • (w-0)‖ ≤ 1/4*‖w-0‖ at hh
    simpa only [hz,sub_zero] using hh
  have hcomp := abs_norm_sub_norm_le x (c • w)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc0] at hcomp
  have hh := abs_le.mp (hcomp.trans hdiff)
  have hwpos := norm_pos_iff.mpr hw0
  have hlo : ‖w‖ ≤ 4*‖x‖ := by nlinarith
  have hhi : ‖x‖ ≤ 2*‖w‖ := by nlinarith
  have hxpos : 0 < ‖x‖ := by linarith
  let u := Real.log (physicalRadiusFlatDisplacement x) -
    Real.log (physicalRadiusFlatDisplacement w) - Real.log c
  have hu : |u| ≤ A*‖x‖^2 := hlog d hd hdhalf φ x w
    (by rw [mem_closedBall,dist_zero_right]; linarith) (norm_pos_iff.mp hxpos) rfl hlo
  have h2 : |2*u| ≤ 8*A*‖w‖^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxpos.le hhi 2) hA.le]
  have hs : |2*u| ≤ 1 := h2.trans (by
    have ha := (lt_div_iff₀ (by positivity : 0 < 8*A)).mp hwa
    nlinarith [mul_le_mul_of_nonneg_left (show ‖w‖^2 ≤ ‖w‖ by nlinarith)
      (show 0 ≤ 8*A by positivity)])
  let X := physicalRadiusFlatDisplacement x
  let W := physicalRadiusFlatDisplacement w
  have hX : 0 < X := hxpos.trans_le (physicalRadiusFlatDisplacement_norm_bounds x).1
  have hW : 0 < W := hwpos.trans_le (physicalRadiusFlatDisplacement_norm_bounds w).1
  have hid : X^2-c^2*W^2 = (Real.exp (2*u)-1)*(c^2*W^2) := by
    change X^2-c^2*W^2 = (Real.exp (2*(Real.log X-Real.log W-Real.log c))-1)*(c^2*W^2)
    rw [two_mul,Real.exp_add,← sq,Real.exp_sub,Real.exp_sub,Real.exp_log hX,Real.exp_log hW,Real.exp_log hc0]
    field_simp
  have hbound : c^2*W^2 ≤ 4*‖w‖^2 := by
    have hwle : W ≤ 2*‖w‖ := (physicalRadiusFlatDisplacement_norm_bounds w).2
    exact (mul_le_of_le_one_left (sq_nonneg W) (by nlinarith : c^2 ≤ 1)).trans
      (by nlinarith [pow_le_pow_left₀ hW.le hwle 2])
  rw [hid,abs_mul,abs_of_nonneg (by positivity : 0 ≤ c^2*W^2)]
  exact (mul_le_mul ((Real.abs_exp_sub_one_le hs).trans
    (mul_le_mul_of_nonneg_left h2 (by norm_num))) hbound (by positivity) (by positivity)).trans
      (by apply le_of_eq; ring)


end SteklovLean.Realization.Finite
