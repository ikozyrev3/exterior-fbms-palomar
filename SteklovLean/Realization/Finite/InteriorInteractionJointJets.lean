module

public import SteklovLean.Realization.Finite.CriticalBackgroundJointJets
public import SteklovLean.Realization.Finite.NonreflectedJointJets
public import SteklovLean.Realization.Finite.ReflectedJointJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Compact relative-coordinate carriers enter the ORIGINAL strict far
native domain for BOTH independently moving heights, uniformly. -/
theorem twoPointCriticalCoordinates_eventually_far
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+z.1.1 ∧
      Real.artanh (realizationCriticalParameter d)+1 < realizationCriticalHeight d+z.1.2 := by
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨A,hA,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  filter_upwards [hgeometry (max M 0) (le_max_right _ _)] with d hd
  intro z hz
  have hn : ‖z‖ ≤ max M 0 := (hM (mem_image_of_mem _ hz)).trans (le_max_left M 0)
  have hx : |z.1.1| ≤ max M 0 := (norm_fst_le z.1).trans ((norm_fst_le z).trans hn)
  have hxp : |z.1.2| ≤ max M 0 := (norm_snd_le z.1).trans ((norm_fst_le z).trans hn)
  exact ⟨(hd z.1.1 hx).1,(hd z.1.2 hxp).1⟩

/-- Genuine joint smoothness of the ACTUAL reflected series, by its exact
order-zero jet-series identity. -/
theorem greenReflectedSeries_joint_contDiffAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (z : (ℝ × ℝ) × ℝ) (ht : Real.artanh c+1 < z.1.1) (hs : Real.artanh c+1 < z.1.2) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => greenReflectedSeries c q.1.2 (q.1.1,q.2)) z := by
  have hh := (greenReflectedMixedJetSeries_joint_contDiffOn 0 0 0 hc hc1).contDiffAt
    (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds ⟨⟨ht,hs⟩,mem_univ _⟩)
  simpa only [greenReflectedMixedJetSeries_zero] using hh

/-- Genuine joint smoothness of the COMPLETE original error, retaining
its ORIGINAL factor TWO on the reflected series. -/
theorem interiorTwoPointError_joint_contDiffAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hcrit : criticality c ≠ 0) (z : (ℝ × ℝ) × ℝ)
    (ht : Real.artanh c+1 < z.1.1) (hs : Real.artanh c+1 < z.1.2)
    (hne : Complex.exp ((z.1.1 : ℂ)+(z.2 : ℂ)*Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => interiorTwoPointError c q.1.1 q.1.2 q.2) z := by
  exact (interiorNonreflectedError_contDiffAt hc hc1 hcrit z hne).sub
    (contDiffAt_const.mul (greenReflectedSeries_joint_contDiffAt hc hc1 z ht hs))

/-- EVERY joint Frechet order of the COMPLETE original two-point error
has the paper source rate on any compact native off-diagonal carrier. -/
theorem interiorTwoPointError_joint_allOrders_source_rate (n : ℕ)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2 : ℂ)*Complex.I) ≠ Complex.exp (z.1.2 : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ => interiorTwoPointError (realizationCriticalParameter d)
        (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2) z‖ ≤ C*d*Real.log (1/d) := by
  obtain ⟨Cn,hCn,hnrate⟩ := interiorNonreflectedError_joint_allOrders_source_rate n hK hsep
  obtain ⟨Cr,hCr,hrrate⟩ := greenReflectedSeries_joint_allOrders_critical_compact_bound n hK
  refine ⟨Cn+2*Cr,by positivity,?_⟩
  filter_upwards [hnrate,hrrate,twoPointCriticalCoordinates_eventually_far hK,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hn hr hfar hdpos hdhalf hl
  intro z hz
  have hd0 : 0 < d := hdpos
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact ne_of_gt hdpos
  have hshift : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      ((realizationCriticalHeight d+q.1.1,realizationCriticalHeight d+q.1.2),q.2)) z := by fun_prop
  have hne := relativeComplexPoints_translate_ne (realizationCriticalHeight d) z.1.1 z.1.2 z.2 (hsep z hz)
  have hN : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => interiorNonreflectedError (realizationCriticalParameter d)
      (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2) z := by
    convert! (interiorNonreflectedError_contDiffAt hc.1 hc.2 hcrit _ hne).comp z hshift using 1
  have hR : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => greenReflectedSeries (realizationCriticalParameter d)
      (realizationCriticalHeight d+q.1.2) (realizationCriticalHeight d+q.1.1,q.2)) z := by
    convert! (greenReflectedSeries_joint_contDiffAt hc.1 hc.2 _ (hfar z hz).1 (hfar z hz).2).comp z hshift using 1
  have hlog : 1 ≤ Real.log (1/d) := by rw [one_div,Real.log_inv]; linarith
  have hpow : d^(40 : ℕ) ≤ d*Real.log (1/d) := by
    have hp : d^40 ≤ d := by
      calc
        d^40 = d*d^39 := by ring
        _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd0.le (by linarith : d ≤ 1)) hd0.le
        _ = d := mul_one d
    exact hp.trans (by nlinarith only [mul_le_mul_of_nonneg_left hlog hd0.le])
  have hRb : ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ => 2*greenReflectedSeries (realizationCriticalParameter d)
      (realizationCriticalHeight d+q.1.2) (realizationCriticalHeight d+q.1.1,q.2)) z‖ ≤
        2*Cr*(d*Real.log (1/d)) := by
    change ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) • greenReflectedSeries (realizationCriticalParameter d)
      (realizationCriticalHeight d+q.1.2) (realizationCriticalHeight d+q.1.1,q.2)) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hR.of_le (by simp)),norm_smul,show ‖(2 : ℝ)‖ = 2 by norm_num]
    have hh := (hr z hz).trans (mul_le_mul_of_nonneg_left hpow hCr.le)
    nlinarith only [hh]
  change ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × ℝ =>
    interiorNonreflectedError (realizationCriticalParameter d) (realizationCriticalHeight d+q.1.1)
      (realizationCriticalHeight d+q.1.2) q.2-
      2*greenReflectedSeries (realizationCriticalParameter d) (realizationCriticalHeight d+q.1.2)
        (realizationCriticalHeight d+q.1.1,q.2)) z‖ ≤ _
  rw [fun_iteratedFDeriv_sub_apply
    (f := fun q : (ℝ × ℝ) × ℝ => interiorNonreflectedError (realizationCriticalParameter d)
      (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2)
    (g := fun q : (ℝ × ℝ) × ℝ => 2*greenReflectedSeries (realizationCriticalParameter d)
      (realizationCriticalHeight d+q.1.2) (realizationCriticalHeight d+q.1.1,q.2))
    (hN.of_le (by simp)) ((contDiffAt_const.mul hR).of_le (by simp))]
  have hh := (norm_sub_le _ _).trans (add_le_add (hn z hz) hRb)
  exact hh.trans_eq (by ring)

/-- Joint native FOUR-coordinate germ of the ACTUAL field minus the ORIGINAL
flat-log target. Both original source and evaluation angles move independently. -/
theorem interiorCylinderTwoAnglePullback_joint_error_germ {c T : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (base : AddCircle (2*Real.pi))
    (z : (ℝ × ℝ) × (ℝ × ℝ))
    (ht : Real.artanh c < T+z.1.1) (hs : Real.artanh c < T+z.1.2)
    (hne : Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) => interiorCylinderTwoAnglePullback c base
      (T+q.1.1) (T+q.1.2) q.2.1 q.2.2-interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2) =ᶠ[𝓝 z]
      (fun q => interiorTwoPointError c (T+q.1.1) (T+q.1.2) (q.2.1-q.2.2)) := by
  have hF : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Complex.exp ((q.1.1 : ℂ)+(q.2.1 : ℂ)*Complex.I)) := by fun_prop
  have hG : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Complex.exp ((q.1.2 : ℂ)+(q.2.2 : ℂ)*Complex.I)) := by fun_prop
  have hT : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => T+q.1.1) := by fun_prop
  have hS : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => T+q.1.2) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hT).mem_nhds ht,
    (isOpen_lt continuous_const hS).mem_nhds hs,(isOpen_ne_fun hF hG).mem_nhds hne] with q hqt hqs hqn
  have hh := interiorCylinderTwoAnglePullback_mixed_error_eq 0 0 0 0 hc hc1 base T
    q.1.1 q.1.2 q.2.1 q.2.2 hqt hqs hqn
  simpa only [fourCoordinateMixedDerivative,zero_add,iteratedDeriv_zero,pow_zero,one_mul] using hh

/-- Genuine JOINT C-infinity of the ORIGINAL native four-coordinate field
error, including equal-height distinct-angle points. Only native far germs are used. -/
theorem interiorCylinderTwoAnglePullback_joint_error_contDiffAt {c T : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hcrit : criticality c ≠ 0)
    (base : AddCircle (2*Real.pi)) (z : (ℝ × ℝ) × (ℝ × ℝ))
    (ht : Real.artanh c+1 < T+z.1.1) (hs : Real.artanh c+1 < T+z.1.2)
    (hne : Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => interiorCylinderTwoAnglePullback c base
      (T+q.1.1) (T+q.1.2) q.2.1 q.2.2-interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2) z := by
  have hn := relativeComplexPoints_translate_ne T z.1.1 z.1.2 (z.2.1-z.2.2)
    ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hne)
  have hh := interiorTwoPointError_joint_contDiffAt hc hc1 hcrit
    ((T+z.1.1,T+z.1.2),z.2.1-z.2.2) ht hs hn
  have hmap : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((T+q.1.1,T+q.1.2),q.2.1-q.2.2)) z := by fun_prop
  have hf : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      interiorTwoPointError c (T+q.1.1) (T+q.1.2) (q.2.1-q.2.2)) z := by
    convert! hh.comp z hmap using 1
  exact hf.congr_of_eventuallyEq (interiorCylinderTwoAnglePullback_joint_error_germ hc hc1 base z
    (by linarith) (by linarith) hne)

/-- Every JOINT Frechet order of the ACTUAL native field minus its ORIGINAL
flat-log target has the paper source rate in ALL FOUR independent coordinates,
uniformly over every native base angle and any compact original off-diagonal. -/
theorem interiorCylinderTwoAnglePullback_joint_allOrders_source_rate (n : ℕ)
    {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, Complex.exp ((z.1.1 : ℂ)+(z.2.1 : ℂ)*Complex.I) ≠
      Complex.exp ((z.1.2 : ℂ)+(z.2.2 : ℂ)*Complex.I)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ base : AddCircle (2*Real.pi), ∀ z ∈ K,
        ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
            (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2.1 q.2.2-
            interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2) z‖ ≤ C*d*Real.log (1/d) := by
  let L : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
    { toLinearMap :=
        { toFun := fun q => (q.1,q.2.1-q.2.2)
          map_add' := by
            intros
            apply Prod.ext
            · rfl
            · dsimp; ring
          map_smul' := by intros; ext <;> simp [mul_sub] }
      cont := by fun_prop }
  have hLsep : ∀ q ∈ L '' K, Complex.exp ((q.1.1 : ℂ)+(q.2 : ℂ)*Complex.I) ≠ Complex.exp (q.1.2 : ℂ) := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := hq
    exact (twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp (hsep z hz)
  obtain ⟨C,hC,hbound⟩ := interiorTwoPointError_joint_allOrders_source_rate n (hK.image L.continuous) hLsep
  refine ⟨C*(‖L‖^n+1),by positivity,?_⟩
  filter_upwards [hbound,twoPointCriticalCoordinates_eventually_far (hK.image L.continuous),
    realizationCriticalErrorScale_eventually_nonneg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hd hfar hscale hdpos hdhalf
  intro base z hz
  have hc := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0 : ℝ) 1 from ⟨hdpos,by linarith⟩)
  have hcrit : criticality (realizationCriticalParameter d) ≠ 0 := by
    rw [realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
    exact ne_of_gt hdpos
  have hfz := hfar (L z) (mem_image_of_mem _ hz)
  have hn := relativeComplexPoints_translate_ne (realizationCriticalHeight d) (L z).1.1 (L z).1.2 (L z).2
    (hLsep (L z) (mem_image_of_mem _ hz))
  have hnative := interiorTwoPointError_joint_contDiffAt hc.1 hc.2 hcrit
    ((realizationCriticalHeight d+(L z).1.1,realizationCriticalHeight d+(L z).1.2),(L z).2) hfz.1 hfz.2 hn
  have hf : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => interiorTwoPointError (realizationCriticalParameter d)
      (realizationCriticalHeight d+q.1.1) (realizationCriticalHeight d+q.1.2) q.2) (L z) := by
    convert! hnative.comp (L z) (show ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      ((realizationCriticalHeight d+q.1.1,realizationCriticalHeight d+q.1.2),q.2)) (L z) by fun_prop) using 1
  have hb := linearPullback_iteratedFDeriv_norm_bound_at L n z hf
  have hm := mul_le_mul_of_nonneg_right (hd (L z) (mem_image_of_mem _ hz))
    (pow_nonneg (norm_nonneg L) n)
  have he := interiorCylinderTwoAnglePullback_joint_error_germ hc.1 hc.2 base z
    (lt_trans (lt_add_one _) hfz.1)
    (lt_trans (lt_add_one _) hfz.2)
    (hsep z hz)
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  have hh : ‖iteratedFDeriv ℝ n (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      interiorTwoPointError (realizationCriticalParameter d) (realizationCriticalHeight d+q.1.1)
        (realizationCriticalHeight d+q.1.2) (q.2.1-q.2.2)) z‖ ≤
      (C*d*Real.log (1/d))*‖L‖^n := by simpa [L] using hb.trans hm
  have hp := mul_nonneg hC.le hscale
  nlinarith only [hh,hp]

end SteklovLean.Realization.Finite


