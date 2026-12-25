module

public import SteklovLean.Realization.Finite.CriticalBackgroundJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Scalar-to-joint source rates on genuinely moving OPEN domains. Native
membership is an eventual conclusion on the parameter carrier, not global smoothness. -/
theorem scalarLinearPullback_open_allOrders_source_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {K : Set E} {U : ℝ → Set ℝ}
    (hU : ∀ d, IsOpen (U d)) {scale : ℝ → ℝ}
    (hscale : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ scale d)
    {f : ℝ → ℝ → ℝ} (hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (f d) (U d))
    (hcarrier : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ K, L x ∈ U d)
    (hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ t ∈ L '' K, |iteratedDeriv n (f d) t| ≤ C*scale d) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y => f d (L y)) x‖ ≤ C*scale d := by
  intro n
  obtain ⟨C,hC,hbound⟩ := hr n
  refine ⟨C*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [hf,hcarrier,hbound,hscale] with d hd hc hb hs
  intro x hx
  have hh := scalarLinearPullback_iteratedFDeriv_bound L (hU d) hd n (hc x hx)
  have hm := mul_le_mul_of_nonneg_right (hb (L x) (mem_image_of_mem _ hx))
    (pow_nonneg (norm_nonneg L) n)
  exact hh.trans (hm.trans (by nlinarith only [mul_nonneg hC.le hs]))

/-- ALL joint jets of the original scaled interior self regular value have
O(d) on any compact original-coordinate carrier. Only the native far germ is used. -/
theorem criticalInteriorSelfHeightKernel_joint_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
        d*selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)) x‖ ≤ C*d := by
  let L : FiniteDoublingCoordinates I J →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y => doublingOffset y i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := by unfold doublingOffset; fun_prop }
  have hKi := hK.image L.continuous
  obtain ⟨M,hM⟩ := hKi.bddAbove_image continuous_abs.continuousOn
  let U := fun d : ℝ => Ioi (Real.artanh (realizationCriticalParameter d)+1-realizationCriticalHeight d)
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (fun t : ℝ =>
      d*selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d+t)) (U d) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hdpos hdhalf
    have hc := realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
    apply contDiffOn_const.mul
    apply (selfForceR1_contDiffOn_far hc.1 hc.2).comp
      (contDiff_const.add contDiff_id).contDiffOn
    intro t ht
    change Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+t
    have hh : Real.artanh (realizationCriticalParameter d)+1-realizationCriticalHeight d < t := ht
    linarith
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  have hcarrier : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ K, L x ∈ U d := by
    filter_upwards [hgeometry (max M 0) (le_max_right _ _)] with d hd
    intro x hx
    have hb : |L x| ≤ max M 0 :=
      (hM (mem_image_of_mem abs (mem_image_of_mem _ hx))).trans (le_max_left M 0)
    have hh := (hd (L x) hb).1
    change Real.artanh (realizationCriticalParameter d)+1-realizationCriticalHeight d < L x
    linarith
  have hscale : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ d := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact le_of_lt hd
  have hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ t ∈ L '' K, |iteratedDeriv n (fun u => d*selfForceR1 (realizationCriticalParameter d)
        (realizationCriticalHeight d+u)) t| ≤ C*d := by
    intro n
    exact ⟨1,by norm_num,by simpa only [one_mul] using criticalInteriorSelfHeight_allOrders_linear_rate n hKi⟩
  simpa [L] using scalarLinearPullback_open_allOrders_source_rate L (fun d => isOpen_Ioi)
    hscale hf hcarrier hr

/-- Complete ORIGINAL variable-waist interior self term in a full height error. -/
def doublingFullSelfHeightError {I J : Type*} (d : ℝ) (i : I)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  doublingFullWeight y i*(d*selfForceR1 (realizationCriticalParameter d)
    (realizationCriticalHeight d+doublingOffset y i))

/-- Exact equality with the ORIGINAL native self regular-part contribution. -/
theorem doublingFullSelfHeightError_eq_native {I J : Type*}
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/2)) (y : FiniteDoublingCoordinates I J)
    (hdom : ∀ i, Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+doublingOffset y i)
    (i : I) :
    doublingFullSelfHeightError d i y =
      doublingFullWeight y i*(d*interiorCylinderPoleRegularPart (realizationCriticalParameter d)
        ((criticalFiniteDoublingData d y hdom).fullPole i) ((criticalFiniteDoublingData d y hdom).fullPole i).1) := by
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  rw [interiorCylinderPoleRegularPart_at_pole hc.1 hc.2]
  rfl

/-- Actual joint smoothness of the weighted native self height on its strict
original far domain, with source waist and height varying simultaneously. -/
theorem doublingFullSelfHeightError_contDiffAt
    {I J : Type*} [Fintype I] [Fintype J] {d : ℝ}
    (hd : d ∈ Ioo (0 : ℝ) (1/2)) (i : I) (x : FiniteDoublingCoordinates I J)
    (hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+doublingOffset x i) :
    ContDiffAt ℝ ∞ (doublingFullSelfHeightError d i) x := by
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have hs := (selfForceR1_contDiffOn_far hc.1 hc.2).contDiffAt (isOpen_Ioi.mem_nhds hfar)
  have ho : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
  have hw : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) x := by
    unfold doublingFullWeight; fun_prop
  apply hw.mul
  apply contDiffAt_const.mul
  convert! hs.comp x ho using 1

/-- Every joint jet of the COMPLETE variable-waist native interior self
height is O(d) on arbitrary compact original-coordinate carriers. -/
theorem doublingFullSelfHeightError_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingFullSelfHeightError d i) x‖ ≤ C*d := by
  have hoff : Continuous (fun y : FiniteDoublingCoordinates I J => doublingOffset y i) := by
    unfold doublingOffset; fun_prop
  obtain ⟨M,hM⟩ := (hK.image hoff).bddAbove_image continuous_abs.continuousOn
  let B := max M 0+1
  let U : Set (FiniteDoublingCoordinates I J) := {y | |doublingOffset y i| < B}
  have hU : IsOpen U := isOpen_Iio.preimage hoff.abs
  have hKU : K ⊆ U := by
    intro x hx
    have hh := hM (mem_image_of_mem abs (mem_image_of_mem _ hx))
    change |doublingOffset x i| < B
    dsimp [B]
    linarith [le_max_left M 0]
  have hg : ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) U := by
    intro x hx
    have hh : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) x := by
      unfold doublingFullWeight; fun_prop
    exact hh.contDiffWithinAt
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
      d*selfForceR1 (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)) U := by
    filter_upwards [hgeometry B (by dsimp [B]; positivity),self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hgeom hdpos hdhalf
    have hc := realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
    intro x hx
    have hs := (selfForceR1_contDiffOn_far hc.1 hc.2).contDiffAt
      (isOpen_Ioi.mem_nhds (hgeom (doublingOffset x i) (le_of_lt hx)).1)
    have ho : ContDiffAt ℝ ∞ (fun y : FiniteDoublingCoordinates I J =>
        realizationCriticalHeight d+doublingOffset y i) x := by unfold doublingOffset; fun_prop
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_const.mul
    convert! hs.comp x ho using 1
  have he := compactSmoothMultiplier_allOrders_linear_rate hU hK hKU hg hf
    (criticalInteriorSelfHeightKernel_joint_allOrders_compact_rate i hK)
  intro n
  obtain ⟨C,hC,hbound⟩ := he n
  refine ⟨C,hC,hbound.mono ?_⟩
  intro d hd x hx
  change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    doublingFullWeight y i*(d*selfForceR1 (realizationCriticalParameter d)
      (realizationCriticalHeight d+doublingOffset y i))) x‖ ≤ _
  exact hd x hx

/-- ORIGINAL own radial-force correction, with the original source-fixed
regular-lift derivative and the prescribed physical subtraction w/2. -/
def doublingFullSelfRadialError {I J : Type*} (d : ℝ) (i : I)
    (y : FiniteDoublingCoordinates I J) : ℝ :=
  interiorPoleRadialSelfForce (realizationCriticalParameter d)
    (realizationCriticalHeight d+doublingOffset y i)-
      radialW (realizationCriticalHeight d+doublingOffset y i)/2

/-- ALL joint original-coordinate jets of the ORIGINAL corrected own radial
force have O(d*log(1/d)), using genuine smoothness only on the native far tail. -/
theorem doublingFullSelfRadialError_allOrders_compact_rate
    {I J : Type*} [Fintype I] [Fintype J] (i : I)
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K) :
    ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ n (doublingFullSelfRadialError d i) x‖ ≤ C*d*Real.log (1/d) := by
  let L : FiniteDoublingCoordinates I J →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun y => doublingOffset y i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := by unfold doublingOffset; fun_prop }
  have hKi := hK.image L.continuous
  obtain ⟨M,hM⟩ := hKi.bddAbove_image continuous_abs.continuousOn
  let U := fun d : ℝ => Ioi (Real.artanh (realizationCriticalParameter d)+1-realizationCriticalHeight d)
  have hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ContDiffOn ℝ ∞ (fun t : ℝ =>
      interiorPoleRadialSelfForce (realizationCriticalParameter d) (realizationCriticalHeight d+t)-
        radialW (realizationCriticalHeight d+t)/2) (U d) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hdpos hdhalf
    have hc := realizationCriticalParameter_mem_Ioo
      (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
    have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
      rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
      exact ne_of_gt hdpos
    intro t ht
    have hfar : Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+t := by
      have hh : Real.artanh (realizationCriticalParameter d)+1-realizationCriticalHeight d < t := ht
      linarith
    have hs := (interiorPoleRadialSelfForce_centered_contDiffOn_far hc.1 hc.2 hcrit).contDiffAt
      (isOpen_Ioi.mem_nhds hfar)
    have ho : ContDiffAt ℝ ∞ (fun u : ℝ => realizationCriticalHeight d+u) t := by fun_prop
    have hcenter : ContDiffAt ℝ ∞ (fun u : ℝ =>
        interiorPoleRadialSelfForce (realizationCriticalParameter d) (realizationCriticalHeight d+u)-(1/2 : ℝ)) t := by
      convert! hs.comp t ho using 1
    have hw : ContDiffAt ℝ ∞ (fun u : ℝ => (1/2 : ℝ)*(1-radialW (realizationCriticalHeight d+u))) t := by fun_prop
    have hh := hcenter.add hw
    have he : (fun u : ℝ => interiorPoleRadialSelfForce (realizationCriticalParameter d)
        (realizationCriticalHeight d+u)-radialW (realizationCriticalHeight d+u)/2) =
      (fun u => (interiorPoleRadialSelfForce (realizationCriticalParameter d) (realizationCriticalHeight d+u)-(1/2 : ℝ))+
        (1/2 : ℝ)*(1-radialW (realizationCriticalHeight d+u))) := by funext u; ring
    rw [he]
    exact hh.contDiffWithinAt
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  have hcarrier : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ K, L x ∈ U d := by
    filter_upwards [hgeometry (max M 0) (le_max_right _ _)] with d hd
    intro x hx
    have hb : |L x| ≤ max M 0 :=
      (hM (mem_image_of_mem abs (mem_image_of_mem _ hx))).trans (le_max_left M 0)
    have hh := (hd (L x) hb).1
    change Real.artanh (realizationCriticalParameter d)+1-realizationCriticalHeight d < L x
    linarith
  have hr : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ t ∈ L '' K, |iteratedDeriv n (fun u => interiorPoleRadialSelfForce (realizationCriticalParameter d)
        (realizationCriticalHeight d+u)-radialW (realizationCriticalHeight d+u)/2) t| ≤ C*(d*Real.log (1/d)) := by
    intro n
    simpa only [mul_assoc] using criticalSelfForceCorrection_allOrders_source_rate n hKi
  have he := scalarLinearPullback_open_allOrders_source_rate L (fun d => isOpen_Ioi)
    realizationCriticalErrorScale_eventually_nonneg hf hcarrier hr
  intro n
  obtain ⟨C,hC,hbound⟩ := he n
  refine ⟨C,hC,hbound.mono ?_⟩
  intro d hd x hx
  change ‖iteratedFDeriv ℝ n (fun y : FiniteDoublingCoordinates I J =>
    interiorPoleRadialSelfForce (realizationCriticalParameter d) (realizationCriticalHeight d+doublingOffset y i)-
      radialW (realizationCriticalHeight d+doublingOffset y i)/2) x‖ ≤ _
  simpa [L,mul_assoc] using hd x hx

end SteklovLean.Realization.Finite


