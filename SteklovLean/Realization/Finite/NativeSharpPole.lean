module

public import SteklovLean.Realization.Finite.InteriorHeightJointJets
public import SteklovLean.Realization.Finite.NativeSharpJets

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

def nativeFlat (q : ArticlePoleCoordinates) :=
  interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2

theorem native_flat_sharp (n : ℕ) {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    (hangle : ∀ q ∈ K, |q.2.1-q.2.2| ≤ Real.pi) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ →
      ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      Complex.exp ((q.1.1 : ℂ)+(q.2.1 : ℂ)*Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ)+(q.2.2 : ℂ)*Complex.I) →
      r^n * ‖iteratedFDeriv ℝ n nativeFlat q‖ ≤ C*(1+|Real.log r|) := by
  have hHpoint : ∀ q ∈ K, ContDiffAt ℝ ∞ articlePoleSmoothLogPart q := by
    intro q hq
    have hlog := (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip
      (q.1.1 - q.1.2, q.2.1 - q.2.2) (hangle q hq)).of_le
        (m := (∞ : ℕ∞ω)) (by simp)
    have hrelative : ContDiff ℝ ∞ (fun y : ArticlePoleCoordinates =>
        (y.1.1 - y.1.2, y.2.1 - y.2.2)) := by fun_prop
    have hlogComp : ContDiffAt ℝ ∞
        (fun y : ArticlePoleCoordinates => smoothLogarithmicPoleCorrection
          (y.1.1 - y.1.2, y.2.1 - y.2.2)) q := by
      simpa only [Function.comp_def] using hlog.comp q hrelative.contDiffAt
    change ContDiffAt ℝ ∞
      ((fun y : ArticlePoleCoordinates => (y.1.1 - y.1.2) / 2) +
        fun y => smoothLogarithmicPoleCorrection
          (y.1.1 - y.1.2, y.2.1 - y.2.2)) q
    have hlin : ContDiffAt ℝ ∞
        (fun y : ArticlePoleCoordinates => (y.1.1 - y.1.2) / 2) q := by fun_prop
    exact hlin.add hlogComp
  obtain ⟨b,hb⟩ := hK.bddAbove_image (f := fun q => ‖iteratedFDeriv ℝ n articlePoleSmoothLogPart q‖)
    (fun q hq => ((hHpoint q hq).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt)
  let B := |b|+1
  have hB : 0 < B := by unfold B; positivity
  have bound (q) (hq : q ∈ K) : ‖iteratedFDeriv ℝ n articlePoleSmoothLogPart q‖ ≤ B :=
    (hb (mem_image_of_mem _ hq)).trans ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one))
  by_cases hn : n = 0
  · subst n
    refine ⟨B+1+|Real.log κ|,by positivity,?_⟩
    intro q hq r hr hr1 hlo hhi hne
    have hs := bound q hq
    rw [norm_iteratedFDeriv_zero] at hs
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,nativeFlat,
      interiorFlatLogTarget_eq_flatLogNormPole_add_articlePoleSmoothLogPart q hne]
    apply (norm_add_le _ _).trans
    change ‖Real.log ‖articlePoleRelativePlaneCLM q‖‖ + _ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hhi)]
    have hl := Real.log_le_log (mul_pos hκ hr) hlo
    rw [Real.log_mul hκ.ne' hr.ne'] at hl
    nlinarith [mul_nonneg hB.le (abs_nonneg (Real.log r)),neg_le_abs (Real.log κ),neg_le_abs (Real.log r),
      mul_nonneg (abs_nonneg (Real.log κ)) (abs_nonneg (Real.log r))]
  obtain ⟨A,hA,hpole⟩ := exists_flatLogNormPole_jet_bound n (Nat.pos_of_ne_zero hn)
  refine ⟨A*κ⁻¹^n*‖articlePoleRelativePlaneCLM‖^n+B,by positivity,?_⟩
  intro q hq r hr hr1 hlo hhi hne
  have he : nativeFlat =ᶠ[𝓝 q] (fun y => flatLogNormPole (articlePoleRelativePlane y)) +
      articlePoleSmoothLogPart := by
    have hf : Continuous (fun q : ArticlePoleCoordinates =>
        Complex.exp ((q.1.1 : ℂ)+(q.2.1 : ℂ)*Complex.I)) := by fun_prop
    have hg : Continuous (fun q : ArticlePoleCoordinates =>
        Complex.exp ((q.1.2 : ℂ)+(q.2.2 : ℂ)*Complex.I)) := by fun_prop
    filter_upwards [(isOpen_ne_fun hf hg).mem_nhds hne] with y hy
    exact interiorFlatLogTarget_eq_flatLogNormPole_add_articlePoleSmoothLogPart y hy
  let ρ := ‖articlePoleRelativePlaneCLM q‖
  have hp : 0 < ρ := (mul_pos hκ hr).trans_le hlo
  have hne' : articlePoleRelativePlane q ≠ 0 := norm_pos_iff.mp hp
  have hf : ContDiffAt ℝ n (fun y => flatLogNormPole (articlePoleRelativePlane y)) q :=
    (flatLogNormPole_contDiffAt_of_ne_zero hne' n).comp q articlePoleRelativePlaneCLM.contDiff.contDiffAt
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_add_apply hf ((hHpoint q hq).of_le (by simp))]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hr.le n)).trans
  rw [mul_add]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _)))
  refine add_le_add ?_ ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr1)).trans (bound q hq))
  have hratio : r / ρ ≤ κ⁻¹ := by
    rw [← one_div,div_le_div_iff₀ hp hκ,one_mul,mul_comm]
    exact hlo
  have hpull := linearPullback_iteratedFDeriv_norm_bound_at articlePoleRelativePlaneCLM n q
    (flatLogNormPole_contDiffAt_of_ne_zero hne' ∞)
  apply (mul_le_mul_of_nonneg_left (hpull.trans (mul_le_mul_of_nonneg_right
    (hpole _ hne') (by positivity))) (pow_nonneg hr.le n)).trans
  change r^n * (A / ρ^n * _) ≤ _
  rw [← mul_assoc,← mul_div_assoc,mul_comm (r^n),mul_div_assoc,← div_pow]
  gcongr

def nativePoleKernel (d : ℝ) (base : AddCircle (2*Real.pi)) (q : ArticlePoleCoordinates) :=
  interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
    (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2.1 q.2.2

theorem native_pole_sharp (n : ℕ) {K : Set ArticlePoleCoordinates} (hK : IsCompact K)
    (hangle : ∀ q ∈ K, |q.2.1-q.2.2| ≤ Real.pi) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ base, ∀ q ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      κ*r ≤ ‖articlePoleRelativePlaneCLM q‖ →
      ‖articlePoleRelativePlaneCLM q‖ ≤ 1 →
      Complex.exp ((q.1.1 : ℂ)+(q.2.1 : ℂ)*Complex.I) ≠
        Complex.exp ((q.1.2 : ℂ)+(q.2.2 : ℂ)*Complex.I) →
      r^n * ‖iteratedFDeriv ℝ n (nativePoleKernel d base) q‖ ≤ C*(1+|Real.log r|) := by
  obtain ⟨A,hA,ha⟩ := native_flat_sharp n hK hangle hκ
  obtain ⟨B,hB,hb⟩ := exists_nativeCriticalTwoPoint_sharp_jet_bound n hK hκ
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    twoPointCriticalCoordinates_eventually_far (hK.image articlePoleTwoPointRelativeMap.continuous),
    realizationCriticalHeight_weighted_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)]
    with d hd hd0 hd1 hfar hsmall
  intro base q hq r hr hr1 hlo hhi hne
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd0,hd1⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality hd1.le]
    exact ne_of_gt hd0
  have hh := hfar _ (mem_image_of_mem _ hq)
  have hf : ContDiffAt ℝ ∞ (nativePoleKernel d base) q :=
    interiorCylinderTwoAnglePullback_joint_contDiffAt (T := realizationCriticalHeight d)
      hc.1 hc.2 hcrit base q hh.1 hh.2 hne
  have hg : ContDiffAt ℝ ∞ nativeFlat q := interiorFlatLogTarget_joint_contDiffAt q hne
  have he : nativePoleKernel d base - nativeFlat =ᶠ[𝓝 q] nativeCriticalTwoPointError d :=
    interiorCylinderTwoAnglePullback_joint_error_germ (T := realizationCriticalHeight d)
      hc.1 hc.2 base q (lt_trans (lt_add_one _) hh.1) (lt_trans (lt_add_one _) hh.2) hne
  have e := (he.iteratedFDeriv ℝ n).eq_of_nhds
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp))] at e
  rw [sub_eq_iff_eq_add.mp e,add_mul,add_comm (A*_)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hr.le n)).trans
  rw [mul_add]
  refine add_le_add ((hd q hq r hr hr1 hlo hhi hne).trans ?_) (ha q hq r hr hr1 hlo hhi hne)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hsmall.le.trans (le_add_of_nonneg_right (abs_nonneg _))) hB.le


