module

public import SteklovLean.Realization.Finite.BulkReflection
public import SteklovLean.Realization.Finite.EndInterior

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.EndInterior
set_option backward.isDefEq.respectTransparency false

open BulkInterior (extensionField field insertHeight)

theorem extension_eq {c t s : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (base : AddCircle (2 * Real.pi)) (ht : Real.artanh c < s) (hs : s < t) (φ : ℝ) :
    extensionField c s (t,φ) = interiorCylinderTwoPointPullback c base t s φ := by
  have hn : Complex.exp ((t : ℂ) + (φ : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ) := by
    intro he
    have := congrArg norm he
    simp [Complex.norm_exp] at this
    linarith
  have he := interiorCylinderTwoPointPullback_sub_target_eq_error hc hc1 base (ht.trans hs).le ht hn
  unfold interiorTwoPointError at he
  simp only [extensionField, field]
  linarith

theorem field_smooth {A c t s : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ha : |c⁻¹ - Real.artanh c| ≤ A) (ht : 0 ≤ s) (hs : s+1 ≤ t) (φ : ℝ) :
    ContDiffAt ℝ ∞ (field c s) (t,φ) := by
  let p := params c t s φ
  have he : (fun z => (p,z-(t,φ))) (t,φ) = (p,0) := by simp
  have h := smooth (p := p) (mem ha ht hs φ).1
  change ContDiffAt ℝ ∞ profile (p,0) at h
  rw [← he] at h
  have hh := h.comp (t,φ) (f := fun z => (p,z-(t,φ))) (by fun_prop)
  apply (hh.const_smul (1+t)).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually
    (lt_mem_nhds (show s < (t,φ).1 by dsimp; linarith))] with z hz
  change field c s z = (1+t) • profile (params c t s φ,z.1-t,z.2-φ)
  rw [profile_eq hc hc1 hd _ _ _ _ _ (by linarith)]
  simp [smul_eq_mul, show 1+t ≠ 0 by linarith]

theorem full_bound (A b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℝ}, 0 < c → c < 1 → criticality c ≠ 0 →
      |c⁻¹ - Real.artanh c| ≤ A → 1 ≤ b-2*Real.artanh c →
      ∀ t s φ : ℝ, 0 < t → b < s → s+1 ≤ t →
      ContDiffAt ℝ ∞ (extensionField c s) (t,φ) ∧
      ‖iteratedFDeriv ℝ n (extensionField c s) (t,φ)‖ ≤ B * (1+t) := by
  obtain ⟨C,hC,hbound⟩ := BulkReflection.greenReflectedMixedJetSeries_joint_allOrders_far_bound
    (le_refl 0) hb n 0 0 0
  obtain ⟨D,hD,hfield⟩ := bound A n
  refine ⟨D+2*(C*‖insertHeight‖^n), by positivity, ?_⟩
  intro c hc hc1 hd ha hg t s φ ht hs hts
  have hg' : 1 ≤ 0+b-2*Real.artanh c := by simpa
  let f := fun q : (ℝ × ℝ) × ℝ => greenReflectedSeries c q.1.2 (q.1.1,q.2)
  have hf : ContDiffAt ℝ ∞ f ((t,s),φ) := by
    have hh := (BulkReflection.greenReflectedMixedJetSeries_joint_contDiffOn
      (le_refl 0) hb 0 0 0 hc hc1 hg').contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds (x := ((t,s),φ)) ⟨⟨ht,hs⟩,mem_univ φ⟩)
    simpa only [greenReflectedMixedJetSeries_zero] using hh
  have hnorm : ‖iteratedFDeriv ℝ n f ((t,s),φ)‖ ≤ C := by
    have hh := hbound c hc hc1 hg' ((t,s),φ) ht hs
    simp only [greenReflectedMixedJetSeries_zero] at hh
    exact hh.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by linarith)))
  let a : (ℝ × ℝ) × ℝ := ((0,s),0)
  have he (z : ℝ × ℝ) : a + insertHeight z = ((z.1,s),z.2) := by simp [a,insertHeight]
  have hf' : ContDiffAt ℝ ∞ f (a+insertHeight (t,φ)) := by rw [he]; exact hf
  have hR : ContDiffAt ℝ ∞ (greenReflectedSeries c s) (t,φ) := by
    have hh := hf'.comp (t,φ) (f := fun z => a+insertHeight z) (by fun_prop)
    simpa only [Function.comp_def,he,f,Prod.mk.eta] using hh
  have hN := field_smooth hc hc1 hd ha (hb.trans hs.le) hts φ
  refine ⟨hN.sub (contDiffAt_const.mul hR), ?_⟩
  have hh := affineLinearPullback_iteratedFDeriv_norm_bound_at insertHeight a n (t,φ) hf'
  simp only [he,f,Prod.mk.eta] at hh
  change ‖iteratedFDeriv ℝ n (fun z => field c s z - (2:ℝ) • greenReflectedSeries c s z) (t,φ)‖ ≤ _
  rw [fun_iteratedFDeriv_sub_apply (f := field c s) (g := fun z => (2:ℝ) • greenReflectedSeries c s z)
    (hN.of_le (by simp)) ((contDiffAt_const.mul hR).of_le (by simp))]
  apply (norm_sub_le _ _).trans
  rw [iteratedFDeriv_const_smul_apply' (hR.of_le (by simp)),norm_smul,show ‖(2 : ℝ)‖ = 2 by norm_num]
  rw [add_mul]
  refine add_le_add (hfield hc hc1 hd ha t s φ (hb.trans hs.le) hts) ?_
  exact le_trans
    (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hnorm (by positivity))) (by norm_num))
    (le_mul_of_one_le_right (by positivity) (by linarith))

/-- Upper end bound uniform in the critical pole window. -/
theorem critical_bound (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ s : ℝ, realizationCriticalHeight d - 1 ≤ s →
      s ≤ realizationCriticalHeight d + 1 → ∀ t φ : ℝ,
        realizationCriticalHeight d + 2 ≤ t →
        let c := realizationCriticalParameter d
        (∀ base, extensionField c s (t,φ) = interiorCylinderTwoPointPullback c base t s φ) ∧
        ContDiffAt ℝ ∞ (extensionField c s) (t,φ) ∧
        ‖iteratedFDeriv ℝ n (extensionField c s) (t,φ)‖ ≤ B * (1+t) := by
  obtain ⟨C,hC,hbound⟩ := criticalPhysicalLogConstants_eventually_bound
  obtain ⟨B,hB,hfull⟩ := full_bound (2+C) (1+2*C) (by positivity) n
  obtain ⟨_,_,hfar⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound,hfar (2+2*C) (by positivity), self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hbd hh hd hd'
  intro s hs hs' t φ ht
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hp := Real.artanh_pos hc
  have ha : |Real.artanh (realizationCriticalParameter d)| ≤ C :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hbd
  have hi : (realizationCriticalParameter d)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hc.1]
    linarith [realizationCriticalParameter_ge_half hd'.le]
  have hh' := (hh (-(2+2*C)) (by rw [abs_neg,abs_of_pos (by positivity)])).1
  refine ⟨fun base => extension_eq hc.1 hc.2 base (by linarith [le_abs_self (Real.artanh (realizationCriticalParameter d))]) (by linarith) φ,
    hfull hc.1 hc.2 ?_ ?_ ?_ t s φ (by linarith) (by linarith) (by linarith)⟩
  · rw [realizationCriticalParameter_criticality (by linarith)]
    exact hd.ne'
  · exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_pos (inv_pos.mpr hc.1)]; exact hi) ha)
  · linarith [le_abs_self (Real.artanh (realizationCriticalParameter d))]


