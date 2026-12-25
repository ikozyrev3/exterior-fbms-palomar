module

public import SteklovLean.Realization.Finite.BoundaryForceWeightedJets
public import SteklovLean.Realization.Finite.CriticalBackgroundJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Scalar source estimates transfer to genuine joint operator norms on an
arbitrary parameter carrier, at any nonnegative source error scale. -/
theorem scalarLinearPullback_allOrders_source_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {K : Set E}
    {scale : ℝ → ℝ} (hscale : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ scale d)
    {f : ℝ → ℝ → ℝ} (hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiff ℝ ∞ (f d))
    (hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ t ∈ L '' K, |iteratedDeriv n (f d) t| ≤ C*scale d) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y => f d (L y)) x‖ ≤ C*scale d := by
  intro n
  obtain ⟨C,hC,hbound⟩ := hr n
  refine ⟨C*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [hf,hbound,hscale] with d hd hb hs
  intro x hx
  have hh := scalarLinearPullback_iteratedFDeriv_bound L isOpen_univ hd.contDiffOn n
    (x := x) (mem_univ (L x))
  have hm := mul_le_mul_of_nonneg_right (hb (L x) (mem_image_of_mem _ hx))
    (pow_nonneg (norm_nonneg L) n)
  exact hh.trans (hm.trans (by nlinarith only [mul_nonneg hC.le hs]))

/-- The original error scale is nonnegative near its source endpoint. -/
theorem realizationCriticalErrorScale_eventually_nonneg :
    ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ d*Real.log (1/d) := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hdpos hd1
  have hd0 : 0 < d := hdpos
  have hl : 0 ≤ Real.log (1/d) := Real.log_nonneg ((le_div_iff₀ hd0).mpr (by simpa using hd1.le))
  exact mul_nonneg hd0.le hl

/-- All genuine joint coordinate jets of the ORIGINAL background height
kernel have the precise d*log(1/d) source rate on arbitrary compact carriers. -/
theorem criticalBackgroundHeightKernel_joint_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)-
          2*realizationCriticalParameter 0) x‖ ≤ C*d*Real.log (1/d) := by
  let L : FiniteDoublingCoordinates I J →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y => doublingOffset y i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := by unfold doublingOffset; fun_prop }
  obtain ⟨M,hM⟩ := (hK.image L.continuous).bddAbove_image continuous_abs.continuousOn
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiff ℝ ∞ (fun t : ℝ =>
      upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+t)-2*realizationCriticalParameter 0) := by
    filter_upwards [] with d
    exact ((upsilon_contDiff _).comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ t ∈ L '' K, |iteratedDeriv n (fun u => upsilon (realizationCriticalParameter d)
        (realizationCriticalHeight d+u)-2*realizationCriticalParameter 0) t| ≤ C*(d*Real.log (1/d)) := by
    intro n
    obtain ⟨C,hC,hbound⟩ := upsilon_critical_height_allOrders_source_rate n (le_max_right M 0)
    refine ⟨C,hC,hbound.mono ?_⟩
    intro d hd t ht
    have hb : |t| ≤ max M 0 := (hM (mem_image_of_mem abs ht)).trans (le_max_left M 0)
    simpa only [mul_assoc] using hd t hb
  simpa [L,mul_assoc] using scalarLinearPullback_allOrders_source_rate L
    realizationCriticalErrorScale_eventually_nonneg hf hr

/-- All joint jets of the ORIGINAL normalized background radial-force
kernel, before multiplying by the original background/own-waist ratio. -/
theorem criticalBackgroundRadialKernel_joint_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        deriv (upsilon (realizationCriticalParameter d))
          (realizationCriticalHeight d+doublingOffset y i)/d+1) x‖ ≤ C*d*Real.log (1/d) := by
  let L : FiniteDoublingCoordinates I J →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y => doublingOffset y i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := by unfold doublingOffset; fun_prop }
  obtain ⟨M,hM⟩ := (hK.image L.continuous).bddAbove_image continuous_abs.continuousOn
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiff ℝ ∞ (fun t : ℝ =>
      deriv (upsilon (realizationCriticalParameter d)) (realizationCriticalHeight d+t)/d+1) := by
    filter_upwards [] with d
    have hh : ContDiff ℝ ∞ (deriv (upsilon (realizationCriticalParameter d))) :=
      (contDiff_infty_iff_deriv.mp (upsilon_contDiff _)).2
    exact ((hh.comp (contDiff_const.add contDiff_id)).div_const d).add contDiff_const
  have hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ t ∈ L '' K, |iteratedDeriv n (fun u => deriv (upsilon (realizationCriticalParameter d))
        (realizationCriticalHeight d+u)/d+1) t| ≤ C*(d*Real.log (1/d)) := by
    intro n
    obtain ⟨C,hC,hbound⟩ := upsilon_critical_normalized_derivative_allOrders_source_rate n (le_max_right M 0)
    refine ⟨C,hC,hbound.mono ?_⟩
    intro d hd t ht
    have hb : |t| ≤ max M 0 := (hM (mem_image_of_mem abs ht)).trans (le_max_left M 0)
    have he : (fun u : ℝ => deriv (fun z : ℝ => upsilon (realizationCriticalParameter d)
        (realizationCriticalHeight d+z)) u/d+1) =
        (fun u => deriv (upsilon (realizationCriticalParameter d)) (realizationCriticalHeight d+u)/d+1) := by
      funext u
      rw [deriv_comp_const_add]
    have hh := hd t hb
    rw [he] at hh
    simpa only [mul_assoc] using hh
  simpa [L,mul_assoc] using scalarLinearPullback_allOrders_source_rate L
    realizationCriticalErrorScale_eventually_nonneg hf hr

/-- Complete ORIGINAL background contribution to a full height error. -/
def doublingBackgroundHeightError {I J : Type*} (d : ℝ) (i : I)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  doublingBackground y*(upsilon (realizationCriticalParameter d)
    (realizationCriticalHeight d+doublingOffset y i)-2*realizationCriticalParameter 0)

/-- Every joint height-background jet has the source rate, including mixed
variation of the original background parameter and pole coordinates. -/
theorem doublingBackgroundHeightError_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingBackgroundHeightError d i) x‖ ≤ C*d*Real.log (1/d) := by
  have hg : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBackground y) univ := by
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBackground y) x := by
      unfold doublingBackground; fun_prop
    exact hh.contDiffWithinAt
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞
      (fun y : FiniteDoublingCoordinates I J => upsilon (realizationCriticalParameter d)
        (realizationCriticalHeight d+doublingOffset y i)-2*realizationCriticalParameter 0) univ := by
    filter_upwards [] with d
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
        realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
    exact (((upsilon_contDiff _).contDiffAt.comp x hh).sub contDiffAt_const).contDiffWithinAt
  have hr := criticalBackgroundHeightKernel_joint_allOrders_compact_rate i hK
  have he := compactSmoothMultiplier_allOrders_source_rate isOpen_univ hK (subset_univ K) hg
    realizationCriticalErrorScale_eventually_nonneg hf
    (show ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J => upsilon (realizationCriticalParameter d)
        (realizationCriticalHeight d+doublingOffset y i)-2*realizationCriticalParameter 0) x‖ ≤ C*(d*Real.log (1/d)) by
      simpa only [mul_assoc] using hr)
  intro n
  obtain ⟨C,hC,hbound⟩ := he n
  refine ⟨C,hC,hbound.mono ?_⟩
  intro d hd x hx
  change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J => doublingBackground y*
    (upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)-
      2*realizationCriticalParameter 0)) x‖ ≤ _
  simpa only [mul_assoc] using hd x hx

/-- Complete ORIGINAL normalized background contribution to a full radial
force error, including the original own full-pole waist. -/
def doublingBackgroundRadialError {I J : Type*} (d : ℝ) (i : I)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  (doublingBackground y/doublingFullWeight y i)*
    (deriv (upsilon (realizationCriticalParameter d)) (realizationCriticalHeight d+doublingOffset y i)/d+1)

/-- All joint normalized radial-background jets have the precise source rate
on every compact positive ORIGINAL own-waist carrier. No multiplier jet is assumed. -/
theorem doublingBackgroundRadialError_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, 0 < doublingFullWeight x i) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingBackgroundRadialError d i) x‖ ≤ C*d*Real.log (1/d) := by
  let U : Set (FiniteDoublingCoordinates I J) := {y | 0 < doublingFullWeight y i}
  have hw : Continuous (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) := by
    unfold doublingFullWeight; fun_prop
  have hU : IsOpen U := isOpen_Ioi.preimage hw
  have hg : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBackground y/doublingFullWeight y i) U := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingBackground y) x := by
      unfold doublingBackground; fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) x := by
      unfold doublingFullWeight; fun_prop
    exact (h1.div h2 (ne_of_gt hx)).contDiffWithinAt
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞
      (fun y : FiniteDoublingCoordinates I J => deriv (upsilon (realizationCriticalParameter d))
        (realizationCriticalHeight d+doublingOffset y i)/d+1) U := by
    filter_upwards [] with d
    have hh : ContDiff ℝ ∞ (deriv (upsilon (realizationCriticalParameter d))) :=
      (contDiff_infty_iff_deriv.mp (upsilon_contDiff _)).2
    intro x hx
    have ho : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
        realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
    exact (((hh.contDiffAt.comp x ho).div_const d).add contDiffAt_const).contDiffWithinAt
  have hr := criticalBackgroundRadialKernel_joint_allOrders_compact_rate i hK
  have he := compactSmoothMultiplier_allOrders_source_rate hU hK hpos hg
    realizationCriticalErrorScale_eventually_nonneg hf
    (show ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J => deriv (upsilon (realizationCriticalParameter d))
        (realizationCriticalHeight d+doublingOffset y i)/d+1) x‖ ≤ C*(d*Real.log (1/d)) by
      simpa only [mul_assoc] using hr)
  intro n
  obtain ⟨C,hC,hbound⟩ := he n
  refine ⟨C,hC,hbound.mono ?_⟩
  intro d hd x hx
  change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    (doublingBackground y/doublingFullWeight y i)*
      (deriv (upsilon (realizationCriticalParameter d)) (realizationCriticalHeight d+doublingOffset y i)/d+1)) x‖ ≤ _
  simpa only [mul_assoc] using hd x hx

end SteklovLean.Realization.Finite


