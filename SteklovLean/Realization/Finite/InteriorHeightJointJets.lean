module

public import SteklovLean.Realization.Finite.InteriorInteractionJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Smoothness of the original flat target in independent height/angle ordering. -/
theorem interiorFlatLogTarget_joint_contDiffAt (z : (ℝ × ℝ) × (ℝ × ℝ))
    (hne : Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2) z := by
  have hh := interiorFlatLogTarget_contDiffAt ((z.1.1,z.2.1),(z.1.2,z.2.2)) hne
  exact hh.comp z (show ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    ((q.1.1,q.2.1),(q.1.2,q.2.2))) z by fun_prop)

/-- Compact off-diagonals bound every joint derivative of the original target. -/
theorem interiorFlatLogTarget_joint_compact_bound (n : ℕ)
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2) z‖ ≤ B := by
  have hc : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2) z‖) K := by
    intro z hz
    exact ((interiorFlatLogTarget_joint_contDiffAt z (hsep z hz)).continuousAt_iteratedFDeriv
      (by simp)).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc
  refine ⟨max B 0+1,by positivity,?_⟩
  intro z hz
  exact (hB (mem_image_of_mem _ hz)).trans (by linarith [le_max_left B 0])

/-- Genuine joint smoothness of the native field on its strict far off-diagonal. -/
theorem interiorCylinderTwoAnglePullback_joint_contDiffAt {c T : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hcrit : criticality c ≠ 0)
    (base : AddCircle (2*Real.pi)) (z : (ℝ × ℝ) × (ℝ × ℝ))
    (ht : Real.artanh c+1 < T+z.1.1) (hs : Real.artanh c+1 < T+z.1.2)
    (hne : Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      interiorCylinderTwoAnglePullback c base (T+q.1.1) (T+q.1.2) q.2.1 q.2.2) z := by
  have hh := (interiorCylinderTwoAnglePullback_joint_error_contDiffAt hc hc1 hcrit base z ht hs hne).add
    (interiorFlatLogTarget_joint_contDiffAt z hne)
  simpa only [sub_add_cancel] using hh

/-- All joint derivatives of the unscaled original native field stay bounded
on compact original off-diagonals, uniformly in its native base angle. -/
theorem criticalInteriorOffDiagonal_joint_uniform_bound (n : ℕ)
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ base : AddCircle (2*Real.pi), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
          (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2.1 q.2.2) z‖ ≤ B := by
  obtain ⟨B,hB,hbound⟩ := interiorFlatLogTarget_joint_compact_bound n hK hsep
  obtain ⟨C,hC,herr⟩ := interiorCylinderTwoAnglePullback_joint_allOrders_source_rate n hK hsep
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, C*d*Real.log (1/d) < 1 := by
    have hh : Tendsto (fun d : ℝ => C*d*Real.log (1/d)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_assoc,mul_zero] using realizationCriticalErrorScale_tendsto_zero.const_mul C
    exact hh.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  refine ⟨B+1,by positivity,?_⟩
  have hfar := twoPointCriticalCoordinates_eventually_far
    (hK.image (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      (q.1,q.2.1-q.2.2)) by fun_prop))
  filter_upwards [herr,hsmall,hfar,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hds hdf hdpos hdhalf
  intro base z hz
  have he := hd base z hz
  have hb := hbound z hz
  have ha := norm_sub_norm_le (iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
        (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2.1 q.2.2) z)
    (iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2) z)
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact ne_of_gt hdpos
  have hfz := hdf (z.1,z.2.1-z.2.2) (mem_image_of_mem _ hz)
  have hn := interiorCylinderTwoAnglePullback_joint_contDiffAt hc.1 hc.2 hcrit base z
    hfz.1 hfz.2 (hsep z hz)
  have ht := interiorFlatLogTarget_joint_contDiffAt z (hsep z hz)
  rw [fun_iteratedFDeriv_sub_apply (hn.of_le (by simp)) (ht.of_le (by simp))] at he
  linarith

/-- The actual interior height interaction has O(d) in every JOINT order,
with both pole heights and both pole angles independent. -/
theorem criticalInteriorOffDiagonal_height_joint_linear_rate (n : ℕ)
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ base : AddCircle (2*Real.pi), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        d*interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
          (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2.1 q.2.2) z‖ ≤ B*d := by
  obtain ⟨B,hB,hbound⟩ := criticalInteriorOffDiagonal_joint_uniform_bound n hK hsep
  have hfar := twoPointCriticalCoordinates_eventually_far
    (hK.image (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      (q.1,q.2.1-q.2.2)) by fun_prop))
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound,hfar,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hdf hdpos hdhalf
  intro base z hz
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact ne_of_gt hdpos
  have hfz := hdf (z.1,z.2.1-z.2.2) (mem_image_of_mem _ hz)
  have hn := interiorCylinderTwoAnglePullback_joint_contDiffAt hc.1 hc.2 hcrit base z
    hfz.1 hfz.2 (hsep z hz)
  change ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      d • interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
        (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2.1 q.2.2) z‖ ≤ B*d
  rw [iteratedFDeriv_const_smul_apply' (hn.of_le (by simp)),norm_smul,Real.norm_eq_abs,
    abs_of_pos hdpos]
  exact (mul_le_mul_of_nonneg_left (hd base z hz) (le_of_lt hdpos)).trans_eq (mul_comm d B)

end SteklovLean.Realization.Finite


