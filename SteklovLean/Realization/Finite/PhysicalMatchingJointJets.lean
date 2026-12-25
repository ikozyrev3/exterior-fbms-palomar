module

public import SteklovLean.Realization.Finite.BoundaryHeightScalarJointJets
public import SteklovLean.Realization.Finite.CriticalBackgroundJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Genuine global radial smoothness of the ORIGINAL physical logarithmic
radius, retaining the original annulus scale. -/
theorem annulusRadius_scaled_log_contDiff {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiff ℝ ∞ (fun t : ℝ => Real.log (2*annulusRadius c t)) := by
  have hr : ContDiff ℝ ∞ (annulusRadius c) := by unfold annulusRadius; fun_prop
  exact (contDiff_const.mul hr).log
    (fun t => mul_ne_zero (by norm_num) (annulusRadius_pos hc hc1 t).ne')

/-- EVERY joint original-coordinate jet of the actual scaled physical radius
logarithm has the precise source rate on an arbitrary compact source carrier. -/
theorem criticalPhysicalLogRadius_joint_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        d*Real.log (2*annulusRadius (realizationCriticalParameter d)
          (realizationCriticalHeight d+doublingOffset y i))) x‖ ≤ C*d*Real.log (1/d) := by
  let L : FiniteDoublingCoordinates I J →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y => doublingOffset y i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := by unfold doublingOffset; fun_prop }
  obtain ⟨M,hM⟩ := (hK.image L.continuous).bddAbove_image continuous_abs.continuousOn
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiff ℝ ∞ (fun t : ℝ =>
      d*Real.log (2*annulusRadius (realizationCriticalParameter d) (realizationCriticalHeight d+t))) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hdpos hdhalf
    have hc := realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
    exact contDiff_const.mul ((annulusRadius_scaled_log_contDiff hc.1 hc.2).comp
      (contDiff_const.add contDiff_id))
  have hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ t ∈ L '' K, |iteratedDeriv n (fun u => d*Real.log
        (2*annulusRadius (realizationCriticalParameter d) (realizationCriticalHeight d+u))) t| ≤
          C*(d*Real.log (1/d)) := by
    intro n
    obtain ⟨C,hC,hbound⟩ := criticalPhysicalLogRadius_allOrders_source_rate n (le_max_right M 0)
    refine ⟨C,hC,hbound.mono ?_⟩
    intro d hd t ht
    have hb : |t| ≤ max M 0 := (hM (mem_image_of_mem abs ht)).trans (le_max_left M 0)
    simpa only [mul_assoc] using hd t hb
  simpa [L,mul_assoc] using scalarLinearPullback_allOrders_source_rate L
    realizationCriticalErrorScale_eventually_nonneg hf hr

/-- Literal ORIGINAL physical full-pole matching logarithm, including the
variable source waist and the original annulus radius at its moving height. -/
def doublingFullMatchingLog {I J : Type*} (d : ℝ) (i : I)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  d*doublingFullWeight y i*Real.log (2*annulusRadius (realizationCriticalParameter d)
    (realizationCriticalHeight d+doublingOffset y i)/doublingFullWeight y i)

/-- Genuine joint smoothness of the ORIGINAL physical matching term at a
positive original full-pole waist. -/
theorem doublingFullMatchingLog_contDiffAt {I J : Type*} [Fintype I] [Fintype J]
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2)) (i : I)
    (x : FiniteDoublingCoordinates I J) (hw : 0 < doublingFullWeight x i) :
    ContDiffAt ℝ ∞ (doublingFullMatchingLog d i) x := by
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hweight : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) x := by
    unfold doublingFullWeight; fun_prop
  have hr : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      annulusRadius (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)) x := by
    unfold annulusRadius doublingOffset; fun_prop
  exact (contDiffAt_const.mul hweight).mul
    (((contDiffAt_const.mul hr).div hweight (ne_of_gt hw)).log
      (div_ne_zero (mul_ne_zero (by norm_num) (annulusRadius_pos hc.1 hc.2 _).ne') hw.ne'))

/-- ALL joint original-coordinate Frechet orders of the COMPLETE physical
matching log are O(d*log(1/d)) on any compact positive-own-waist carrier.
The source weight and pole height vary simultaneously. -/
theorem doublingFullMatchingLog_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, 0 < doublingFullWeight x i) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingFullMatchingLog d i) x‖ ≤ C*d*Real.log (1/d) := by
  let U : Set (FiniteDoublingCoordinates I J) := {y | 0 < doublingFullWeight y i}
  have hw : Continuous (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) := by
    unfold doublingFullWeight; fun_prop
  have hU : IsOpen U := isOpen_Ioi.preimage hw
  have hg : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) U := by
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) x := by
      unfold doublingFullWeight; fun_prop
    exact hh.contDiffWithinAt
  have he : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      doublingFullWeight y i*Real.log (doublingFullWeight y i)) U := by
    intro x hx
    exact ((hg.contDiffAt (hU.mem_nhds hx)).mul
      ((hg.contDiffAt (hU.mem_nhds hx)).log (ne_of_gt hx))).contDiffWithinAt
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      d*Real.log (2*annulusRadius (realizationCriticalParameter d)
        (realizationCriticalHeight d+doublingOffset y i))) U := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hdpos hdhalf
    have hc := realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
    intro x hx
    have ho : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
        realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
    exact (contDiffAt_const.mul ((annulusRadius_scaled_log_contDiff hc.1 hc.2).contDiffAt.comp x ho)).contDiffWithinAt
  have hr := criticalPhysicalLogRadius_joint_allOrders_compact_rate i hK
  have hproduct := compactSmoothMultiplier_allOrders_source_rate hU hK hpos hg
    realizationCriticalErrorScale_eventually_nonneg hf
    (show ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J => d*Real.log
        (2*annulusRadius (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i))) x‖ ≤
          C*(d*Real.log (1/d)) by simpa only [mul_assoc] using hr)
  have hdscale : ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      |d| ≤ A*(d*Real.log (1/d)) := by
    refine ⟨1,by norm_num,?_⟩
    filter_upwards [self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd hl
    have hd0 : 0 < d := hd
    have hlog : 1 ≤ Real.log (1/d) := by rw [one_div,Real.log_inv]; linarith
    rw [abs_of_pos hd0,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hlog hd0.le]
  intro n
  obtain ⟨Cp,hCp,hprate⟩ := hproduct n
  obtain ⟨Ce,hCe,herate⟩ := compactSmoothScalarCoefficient_joint_rate hU hK hpos he
    realizationCriticalErrorScale_eventually_nonneg hdscale n
  refine ⟨Cp+Ce,add_pos hCp hCe,?_⟩
  filter_upwards [hprate,herate,hf,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hp heval hfs hdpos hdhalf
  intro x hx
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hsplit : doublingFullMatchingLog d i =ᶠ[𝓝 x]
      (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i*
        (d*Real.log (2*annulusRadius (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)))-
        d*(doublingFullWeight y i*Real.log (doublingFullWeight y i))) := by
    filter_upwards [hw.continuousAt.eventually (Ioi_mem_nhds (hpos x hx))] with y hy
    exact physicalMatchingLog_split hc.1 hc.2 hy d (realizationCriticalHeight d+doublingOffset y i)
  have h1 := (hg.contDiffAt (hU.mem_nhds (hpos x hx))).mul
    (hfs.contDiffAt (hU.mem_nhds (hpos x hx)))
  have h2 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      d*(doublingFullWeight y i*Real.log (doublingFullWeight y i))) x :=
    contDiffAt_const.mul (he.contDiffAt (hU.mem_nhds (hpos x hx)))
  rw [(hsplit.iteratedFDeriv ℝ n).eq_of_nhds,
    fun_iteratedFDeriv_sub_apply
      (f := fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i*
        (d*Real.log (2*annulusRadius (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i))))
      (g := fun y => d*(doublingFullWeight y i*Real.log (doublingFullWeight y i)))
      (h1.of_le (by simp)) (h2.of_le (by simp))]
  have hh := (norm_sub_le _ _).trans (add_le_add (hp x hx) (heval x hx))
  exact hh.trans_eq (by ring)

end SteklovLean.Realization.Finite


