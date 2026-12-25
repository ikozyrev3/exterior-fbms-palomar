module

public import SteklovLean.Realization.Finite.NativeScaledLogJets
public import SteklovLean.Realization.Finite.ShrinkingNativeLogJets
public import SteklovLean.Realization.Finite.ShrinkingNativeTwoPointJets

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

theorem native_log_uniform {ρ : ℝ} (hp : 0 < ρ) (h : ρ ≤ 1) :
    (1+|Real.log ρ|)*ρ^2 ≤ 1 := by
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  rw [abs_of_nonpos (Real.log_nonpos hp.le h)]
  calc
    _ ≤ ρ⁻¹ * ρ^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = ρ := by field_simp
    _ ≤ 1 := h

theorem native_scaled_uniform (n : ℕ) {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ q ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ →
      ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ)*Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ)*Complex.I) →
      r^n * ‖iteratedFDeriv ℝ n (nativeScaledError p) q‖ ≤ A := by
  obtain ⟨B,hB,h⟩ := exists_nativeScaledError_jet_bound n hK
  refine ⟨B*(1+κ⁻¹^n),by positivity,?_⟩
  intro p hp q hq r hr hr1 hlo hhi hne
  let ρ := ‖articlePoleRelativePlaneCLM q‖
  have hρ : 0 < ρ := (mul_pos hκ hr).trans_le hlo
  have hratio : r / ρ ≤ κ⁻¹ := by
    rw [← one_div,div_le_div_iff₀ hρ hκ,one_mul,mul_comm]
    exact hlo
  apply (mul_le_mul_of_nonneg_left (h p hp q hq hρ hhi hne) (pow_nonneg hr.le n)).trans
  change r^n * (B * (1+(1+|Real.log ρ|)*ρ^2/ρ^n)) ≤ _
  rw [mul_left_comm,mul_add,mul_one,← mul_div_assoc,mul_comm (r^n) ((1+_)*_),mul_div_assoc,
    ← div_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_one₀ hr.le hr1)
    ((mul_le_of_le_one_left (by positivity) (native_log_uniform hρ hhi)).trans
      (pow_le_pow_left₀ (by positivity) hratio n))) hB.le

theorem exists_nativeCriticalNonreflected_sharp_jet_bound (n : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      κ * r ≤ ‖articlePoleRelativePlaneCLM q‖ →
      ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) →
      r^n * ‖iteratedFDeriv ℝ n (nativeCriticalNonreflectedError d) q‖ ≤
        C * (1 + realizationCriticalHeight d) * d^20 := by
  obtain ⟨A, hA, ha⟩ := native_scaled_uniform n hK hκ
  refine ⟨3*A, by positivity, ?_⟩
  filter_upwards [nonreflectedCriticalParameters_eventually, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with d hp hd hd1
  intro q hq r hr0 hr1 hlo hhi hne
  dsimp only at hp
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  let a := T - Real.artanh c + c⁻¹
  let p := (Real.exp (-2*T), a/(1+a))
  let k := Real.exp (-2*T)*(1+a)
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,hd1⟩)
  have hcrit : criticality c ≠ 0 := by
    dsimp [c]
    rw [realizationCriticalParameter_criticality hd1.le]
    exact ne_of_gt hd
  have hne' := (twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne
  have he : nativeCriticalNonreflectedError d =ᶠ[𝓝 q]
      (fun y => k * nativeScaledError p y) := by
    have hf : Continuous (fun y : ArticlePoleCoordinates =>
        Complex.exp ((y.1.1 : ℂ) + ((y.2.1-y.2.2 : ℝ) : ℂ)*Complex.I)) := by fun_prop
    have hg : Continuous (fun y : ArticlePoleCoordinates => Complex.exp (y.1.2 : ℂ)) := by fun_prop
    filter_upwards [(isOpen_ne_fun hf hg).mem_nhds hne'] with y hy
    exact interiorNonreflectedError_eq_normalized hc.1 hc.2 hcrit T
      y.1.1 y.1.2 (y.2.1-y.2.2) hp.2.1 hy
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  have hs : ContDiffAt ℝ ∞ (nativeScaledError p) q := by
    have hm : ContDiff ℝ ∞ (fun y : ArticlePoleCoordinates =>
        ((p.1,p.2), ((y.1.1,y.1.2), y.2.1-y.2.2))) := by fun_prop
    have hh := nonreflectedNormalizedFamily_contDiffAt (p, (q.1,q.2.1-q.2.2))
      hp.2.2.1.1.1 hne'
    exact hh.comp q hm.contDiffAt
  change r^n * ‖iteratedFDeriv ℝ n (fun y => k • nativeScaledError p y) q‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k from hp.2.2.2.1)]
  have hb := ha p hp.2.2.1 q hq r hr0 hr1 hlo hhi hne
  have hk : k ≤ 3 * (1+T) * d^20 := hp.2.2.2.2
  rw [mul_left_comm]
  exact (mul_le_mul hk hb (by positivity) (hp.2.2.2.1.trans hk)).trans_eq (by unfold T; ring)


theorem exists_nativeCriticalTwoPoint_sharp_jet_bound (n : ℕ)
    {K : Set ArticlePoleCoordinates} (hK : IsCompact K) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      κ * r ≤ ‖articlePoleRelativePlaneCLM q‖ →
      ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) →
      r^n * ‖iteratedFDeriv ℝ n (nativeCriticalTwoPointError d) q‖ ≤
        C * (1 + realizationCriticalHeight d) * d^20 := by
  obtain ⟨A,hA,ha⟩ := exists_nativeCriticalNonreflected_sharp_jet_bound n hK hκ
  obtain ⟨B,hB,hb⟩ := exists_nativeCriticalReflected_jet_bound n hK
  refine ⟨A+2*B, by positivity, ?_⟩
  filter_upwards [ha,hb,nonreflectedCriticalParameters_eventually,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    twoPointCriticalCoordinates_eventually_far
      (hK.image articlePoleTwoPointRelativeMap.continuous)] with d hd hr hp hd0 hd1 hfar
  intro q hq r hr0 hr1 hlo hhi hne
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,hd1⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality hd1.le]
    exact ne_of_gt hd0
  let L := articlePoleTwoPointRelativeMap
  let z : (ℝ × ℝ) × ℝ := L q
  let g := fun y : (ℝ × ℝ) × ℝ => greenReflectedSeries
    (realizationCriticalParameter d) (realizationCriticalHeight d+y.1.2)
    (realizationCriticalHeight d+y.1.1,y.2)
  have hgf : ContDiffAt ℝ ∞ g z := by
    have hm : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
        ((realizationCriticalHeight d+y.1.1,realizationCriticalHeight d+y.1.2),y.2)) z := by
      fun_prop
    have hh : Real.artanh (realizationCriticalParameter d)+1 <
        realizationCriticalHeight d+z.1.1 ∧
        Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+z.1.2 :=
      hfar (L q) (mem_image_of_mem _ hq)
    have hf : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ =>
        greenReflectedSeries (realizationCriticalParameter d) w.1.2 (w.1.1,w.2))
        ((realizationCriticalHeight d+z.1.1,realizationCriticalHeight d+z.1.2),z.2) :=
      greenReflectedSeries_joint_contDiffAt hc.1 hc.2 _ hh.1 hh.2
    exact hf.comp z hm
  have hng : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
      interiorNonreflectedError (realizationCriticalParameter d)
        (realizationCriticalHeight d+y.1.1) (realizationCriticalHeight d+y.1.2) y.2) z := by
    have hm : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ =>
        ((realizationCriticalHeight d+y.1.1,realizationCriticalHeight d+y.1.2),y.2)) z := by
      fun_prop
    have hn := (twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne
    have hn' := relativeComplexPoints_translate_ne (realizationCriticalHeight d)
      z.1.1 z.1.2 z.2 hn
    have hf : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ =>
        interiorNonreflectedError (realizationCriticalParameter d) w.1.1 w.1.2 w.2)
        ((realizationCriticalHeight d+z.1.1,realizationCriticalHeight d+z.1.2),z.2) :=
      interiorNonreflectedError_contDiffAt hc.1 hc.2 hcrit _ hn'
    exact hf.comp z hm
  have hN : ContDiffAt ℝ ∞ (nativeCriticalNonreflectedError d) q :=
    hng.comp q L.contDiff.contDiffAt
  have hG : ContDiffAt ℝ ∞ (fun y : ArticlePoleCoordinates => g (L y)) q :=
    hgf.comp q L.contDiff.contDiffAt
  have he : nativeCriticalTwoPointError d =
      nativeCriticalNonreflectedError d - (fun y => (2 : ℝ) • g (L y)) := rfl
  have hsub : iteratedFDeriv ℝ n (nativeCriticalTwoPointError d) q =
      iteratedFDeriv ℝ n (nativeCriticalNonreflectedError d) q -
      iteratedFDeriv ℝ n (fun y => (2 : ℝ) • g (L y)) q := by
    rw [he]
    exact fun_iteratedFDeriv_sub_apply
      (f := nativeCriticalNonreflectedError d)
      (g := fun y => (2 : ℝ) • g (L y))
      (hN.of_le (show (n : ℕ∞ω) ≤ ∞ by simp))
      ((contDiffAt_const (c := (2 : ℝ))).mul hG |>.of_le
        (show (n : ℕ∞ω) ≤ ∞ by simp))
  have hg : ‖iteratedFDeriv ℝ n (fun y => (2 : ℝ) • g (L y)) q‖ ≤ 2*B*d^40 := by
    rw [iteratedFDeriv_const_smul_apply' (hG.of_le (by simp)), norm_smul,
      show ‖(2 : ℝ)‖ = 2 by norm_num]
    have hh := hr q hq
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by ring)
  have hdpos : 0 < d := hd0
  have ht : 0 ≤ realizationCriticalHeight d := hp.1
  have hp40 : d^40 ≤ d^20 := pow_le_pow_of_le_one hdpos.le hd1.le (by norm_num)
  have hsmall : r^n * (2*B*d^40) ≤ 2*B*(1+realizationCriticalHeight d)*d^20 := by
    apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr0.le hr1)).trans
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) (by linarith)) hp40
      (by positivity) (by positivity)
  rw [hsub]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hr0.le n)).trans
  rw [mul_add]
  exact (add_le_add (hd q hq r hr0 hr1 hlo hhi hne)
    ((mul_le_mul_of_nonneg_left hg (pow_nonneg hr0.le n)).trans hsmall)).trans_eq (by ring)


