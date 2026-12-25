module

public import SteklovLean.Realization.Analytic.FullPoleTraces

@[expose] public section

/-! **(eq:monopole) for a half centre at the full cuts.** The monopole of a half centre depends on the cut radius `R`; at a full
centre at height at least `a + 5` it is a constant independent of `R`, with conormal derivative zero, up to `O*(R)`. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_82d494e6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Oscillation of a jet between two points in terms of its first derivatives below the height `b`. -/
theorem abs_filledC2HolderJet_sub_strip_le {a b G : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (h1 : ∀ p : FilledCylinder a, p.1.val ≤ b → |values (U.val 1) p| ≤ G)
    (h2 : ∀ p : FilledCylinder a, p.1.val ≤ b → |values (U.val 2) p| ≤ G)
    (s t : Ici a) (hs : s.val ≤ b) (ht : t.val ≤ b) (y y1 : ℝ) :
    |values (U.val 0) (s, (y : AddCircle (2 * Real.pi))) - values (U.val 0) (t, (y1 : AddCircle (2 * Real.pi)))| ≤
      G * |s.val - t.val| + G * |y - y1| := by
  have h3 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := G)
    (f := fun x => values (U.val 0) (halfLineRetraction a x, (y : AddCircle (2 * Real.pi))))
    (f' := fun x => values (U.val 1) (halfLineRetraction a x, (y : AddCircle (2 * Real.pi))))
    (fun x hx => by
      have h := (filledC2HolderJet_radial_derivative U 0 ⟨x, hx.1⟩ (y : AddCircle (2 * Real.pi))).mono
        (Icc_subset_Ici_self : Icc a b ⊆ Ici a)
      have hx' : halfLineRetraction a x = (⟨x, hx.1⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx.1)
      change HasDerivWithinAt _ (values (U.val 1) (halfLineRetraction a x, _)) _ _
      rw [hx']
      exact h)
    (fun x hx => by
      have hx' : halfLineRetraction a x = (⟨x, hx.1⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx.1)
      change |values (U.val 1) (halfLineRetraction a x, _)| ≤ G
      rw [hx']
      exact h1 _ hx.2)
    (⟨t.property, ht⟩ : t.val ∈ Icc a b) (⟨s.property, hs⟩ : s.val ∈ Icc a b)
  have hs' : halfLineRetraction a s.val = s := Subtype.ext (halfLineRetraction_eq s.property)
  have ht' : halfLineRetraction a t.val = t := Subtype.ext (halfLineRetraction_eq t.property)
  simp only [hs', ht', Real.norm_eq_abs] at h3
  have h4 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := G) (s := (univ : Set ℝ))
    (f := fun x : ℝ => values (U.val 0) (t, (x : AddCircle (2 * Real.pi))))
    (f' := fun x : ℝ => values (U.val 2) (t, (x : AddCircle (2 * Real.pi))))
    (fun x _ => (filledC2HolderJet_angular_derivative U 0 t x).hasDerivWithinAt)
    (fun x _ => h2 _ ht) (mem_univ y1) (mem_univ y)
  simp only [Real.norm_eq_abs] at h4
  exact (abs_sub_le _ (values (U.val 0) (t, (y : AddCircle (2 * Real.pi)))) _).trans (add_le_add h3 h4)

/-- The scaled norm on the disk of radius `S` around any centre, from the values near the disk and the scaled norm. -/
theorem filledPhysicalScaledPatch_local_le {d k S : ℝ} (hk : 0 < k) (hklo : 1 / 2 ≤ k) (hS : 0 < S)
    (t : Ici (filledDoublingA d)) (θ1 : ℝ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (E : FilledC2HolderJet (filledDoublingA d) α) (hB : ∀ θ, filledJetRobinValue 0 E θ = 0) {A J K : ℝ} (hA : 0 ≤ A)
    (hJ : 0 ≤ J) (hv : ∀ s : Ici (filledDoublingA d), |s.val - t.val| ≤ 3 * S → ∀ y : ℝ, |y - θ1| ≤ 3 * S →
      |values (E.val 0) (s, (y : AddCircle (2 * Real.pi))) - K| ≤ A)
    (hjet : ∀ h : ℝ, 0 < h → h ≤ S / 4 →
      ‖E - filledCylinderConstantC2Jet (filledDoublingA d) α K‖ * h ^ 2 * (2 * h) ^ (α : ℝ) ≤ J) :
    filledPhysicalScaledPatchC2Norm d hk (t.val, θ1) S
        {w : filledDoublingComplexEndDomain d k (t.val, θ1) | ‖w.val‖ ≤ S}
        (E - filledCylinderConstantC2Jet (filledDoublingA d) α K) ≤ 512 * (25 * A + 130 * J) := by
  set E' := E - filledCylinderConstantC2Jet (filledDoublingA d) α K with hE'
  have hB' : ∀ θ, filledJetRobinValue 0 E' θ = 0 := filledJetRobinValue_sub_constant E hB K
  have he : filledShiftedNeumannJet hα E' hB' 0 = E' := by
    apply filledC2HolderJet_ext_value
    intro p
    have h := filledShiftedNeumannJet_restrict hα E' hB' le_rfl 0 p.1 p.2
    simp only [add_zero] at h
    exact h
  set h := S / (8 * k) with hhdef
  have hh : 0 < h := div_pos hS (by positivity)
  have hstep : h ≤ S / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * k)).mpr
    nlinarith [mul_nonneg hS.le (show 0 ≤ 2 * k - 1 by linarith)]
  have hlocal := filledShiftedNeumannJet_local_interpolation (ℓ := 0) hα E' hB'
    (filledDoublingPhysicalEndCylinderMap d k (t.val, θ1) '' {w | ‖w.val‖ ≤ S}) hh hA hJ (by
      rintro p ⟨z, hz, rfl⟩
      have hz' : ‖z.val‖ ≤ S := hz
      have hre : |z.val.re / k| ≤ 2 * S := by
        rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
        nlinarith [(Complex.abs_re_le_norm z.val).trans hz', mul_nonneg hS.le (show 0 ≤ 2 * k - 1 by linarith)]
      have him : |z.val.im / k| ≤ 2 * S := by
        rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
        nlinarith [(Complex.abs_im_le_norm z.val).trans hz', mul_nonneg hS.le (show 0 ≤ 2 * k - 1 by linarith)]
      refine ⟨θ1 + z.val.im / k, rfl, fun s hs1 hs2 y hy => ?_⟩
      have hzd : filledDoublingA d ≤ t.val + z.val.re / k := z.property
      have hf : (filledShiftedFold (filledDoublingA d) 0 (filledDoublingPhysicalEndCylinderMap d k (t.val, θ1) z)).1.val =
          t.val + z.val.re / k := by
        change filledDoublingA d + |t.val + z.val.re / k - 0 - filledDoublingA d| = _
        rw [sub_zero, abs_of_nonneg (by linarith)]
        ring
      rw [hf] at hs1 hs2
      refine hv s ?_ y ?_
      · rw [abs_le] at hre ⊢
        constructor <;> linarith [hre.1, hre.2]
      · rw [abs_le] at him ⊢
        constructor <;> linarith [hy.1, hy.2])
    (hjet h hh hstep)
  rw [he] at hlocal
  have ht := filledPhysicalScaledPatchC2Norm_le d hk (by positivity : 0 ≤ S / 8) (t.val, θ1)
    {w : filledDoublingComplexEndDomain d k (t.val, θ1) | ‖w.val‖ ≤ S} E'
  rw [show (S / 8) / k = h by rw [hhdef]; field_simp] at ht
  have hs := filledPhysicalScaledPatchC2Norm_eight_le d hk (by positivity : 0 ≤ S / 8) (t.val, θ1) hα1
    {w : filledDoublingComplexEndDomain d k (t.val, θ1) | ‖w.val‖ ≤ S} E'
  rw [show 8 * (S / 8) = S by ring] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (ht.trans hlocal) (by norm_num))

theorem cut_height_abs_le {k S : ℝ} (hk : 0 < k) (hS : 0 ≤ S) (t θ1 : ℝ) (θ : AddCircle (2 * Real.pi)) :
    |(filledPhysicalRadialCurve k (t, θ1) θ S).1 - t| ≤ S / k := by
  change |t + S * 1 * circleCosine (2 * Real.pi) 1 θ / k - t| ≤ _
  rw [add_sub_cancel_left, mul_one, abs_div, abs_mul, abs_of_nonneg hS, abs_of_pos hk]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hS (abs_circleCosine_le_one (2 * Real.pi) 1 θ)) hk.le

/-- The seed vanishes at heights above `t₀ + 4`. -/
theorem logPolePhysicalPeriodizedSeed_far {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (p : ℝ × ℝ) (hp : t0.val + 4 ≤ p.1) : logPolePhysicalPeriodizedSeed t0 θ0 p = 0 := by
  have hklo := filledDoublingScale_ge_half hd0 hd t0.property
  unfold logPolePhysicalPeriodizedSeed physicalCentrePeriodization verticalPeriodization
  refine (tsum_congr fun n => logPoleComplexSeed_zero_outer _ ?_).trans tsum_zero
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  have h2 : ((⟨filledDoublingScale d t0.val * (p.1 - t0.val), filledDoublingScale d t0.val * (p.2 - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I).re =
        filledDoublingScale d t0.val * (p.1 - t0.val) := by simp
  rw [h2]
  refine le_trans ?_ (le_abs_self _)
  nlinarith

section
variable {d δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)

/-- The two estimates behind the traces, near any centre `(t₁, θ₁)`. -/
theorem logPoleCorrection_near_regularValue_at (hcentre : t.val = filledDoublingA d) {L : ℝ}
    (ht : t.val ≤ filledDoublingT d + L) (t1 : Ici (filledDoublingA d)) (θ1 : ℝ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    let E := logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R
    let K := logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0 (t1, (θ1 : AddCircle (2 * Real.pi)))
    let M := logPoleJetBound δ L d hα1.le
    let P := logPoleRegularRate δ L d t.val (t1.val + 3) hα1.le
    (∀ s : Ici (filledDoublingA d), |s.val - t1.val| ≤ 3 * R → ∀ y : ℝ, |y - θ1| ≤ 3 * R →
      |values (E.val 0) (s, (y : AddCircle (2 * Real.pi))) - K| ≤ (6 * M + 84 * P) * (R * (1 + |Real.log R|) ^ 3)) ∧
    ∀ h : ℝ, 0 < h → h ≤ R / 4 →
      ‖E - filledCylinderConstantC2Jet (filledDoublingA d) α K‖ * h ^ 2 * (2 * h) ^ (α : ℝ) ≤
        (2 * M + 12 * P) * (R * (1 + |Real.log R|) ^ 3) := by
  intro E K
  intro M P
  set Y := 1 + |Real.log R| with hYdef
  have hM : 0 ≤ M := logPoleJetBound_nonneg hα1 hδ hδ1 L d
  have hP : 0 ≤ P := logPoleRegularRate_nonneg _ _ _ _ _ _
  have hY : 1 ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
  have hY3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
  have hY23 : Y ^ 2 ≤ Y ^ 3 := pow_le_pow_right₀ hY (by norm_num)
  have hM1 := logPoleCorrectionJet_one_norm_le hd0 hd hα hα1 hδ hδ1 t θ0 ht
  have hgrad (p : FilledCylinder (filledDoublingA d)) (hp : p.1.val ≤ t1.val + 3) :
      |values (E.val 1) p| ≤ (M + 12 * P) * Y ^ 3 ∧ |values (E.val 2) p| ≤ (M + 12 * P) * Y ^ 3 := by
    have h := logPoleCorrectionJet_gradient_le hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht (b := t1.val + 3) p hp hR hR1
    have h1 := (abs_filledC2HolderJet_values_le (logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 1) 1 p).trans hM1
    have h2 := (abs_filledC2HolderJet_values_le (logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 1) 2 p).trans hM1
    have h3 : M ≤ M * Y ^ 3 := le_mul_of_one_le_right hM hY3
    constructor
    · exact h.1.trans (by rw [add_mul]; linarith)
    · exact h.2.trans (by rw [add_mul]; linarith)
  have hb : t1.val ≤ t1.val + 3 := by linarith
  have hK := abs_logPoleRegularValue_le hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht (b := t1.val + 3)
    (t1, (θ1 : AddCircle (2 * Real.pi))) hb
  have hcentreValue := abs_logPoleCorrectionJet_sub_regularValue_le hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht
    (b := t1.val + 3) (t1, (θ1 : AddCircle (2 * Real.pi))) hb hR hR1
  have hRY : 0 ≤ R * Y ^ 3 := by positivity
  constructor
  · intro s hs y hy
    have hs' := abs_le.mp hs
    have h1 := abs_filledC2HolderJet_sub_strip_le E (fun p hp => (hgrad p hp).1) (fun p hp => (hgrad p hp).2) s t1
      (by linarith [hs'.2]) hb y θ1
    have hG : 0 ≤ (M + 12 * P) * Y ^ 3 := by positivity
    have h1' := h1.trans (add_le_add (mul_le_mul_of_nonneg_left hs hG) (mul_le_mul_of_nonneg_left hy hG))
    have h2 := (abs_sub_le (values (E.val 0) (s, (y : AddCircle (2 * Real.pi)))) _ K).trans (add_le_add h1' hcentreValue)
    have h3 : 12 * P * (R * Y ^ 2) ≤ 12 * P * (R * Y ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY23 hR.le) (by positivity)
    refine h2.trans ((add_le_add (le_refl _) h3).trans_eq ?_)
    ring
  · intro h hh hhR
    have h1 := logPoleCorrectionJet_scaled_norm_le hd0 hd hα hα1 hδ hδ1 t θ0 ht hR hR1 hh hhR
    have h2 : ‖E - filledCylinderConstantC2Jet (filledDoublingA d) α K‖ ≤ ‖E‖ + (M + 12 * P) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_filledCylinderConstantC2Jet_le _ α K).trans hK))
    have h3 : (2 * h) ^ (α : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) α.property
    have h4 : h ^ 2 ≤ R := by nlinarith
    have h5 : h ^ 2 * (2 * h) ^ (α : ℝ) ≤ R :=
      (mul_le_mul h4 h3 (by positivity) hR.le).trans_eq (mul_one R)
    have h6 : R ≤ R * Y ^ 3 := le_mul_of_one_le_right hR.le hY3
    calc _ = ‖E - filledCylinderConstantC2Jet (filledDoublingA d) α K‖ * (h ^ 2 * (2 * h) ^ (α : ℝ)) := by ring
      _ ≤ (‖E‖ + (M + 12 * P)) * (h ^ 2 * (2 * h) ^ (α : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ‖E‖ * h ^ 2 * (2 * h) ^ (α : ℝ) + (M + 12 * P) * (h ^ 2 * (2 * h) ^ (α : ℝ)) := by ring
      _ ≤ M * R + (M + 12 * P) * R := add_le_add h1 (mul_le_mul_of_nonneg_left h5 (by positivity))
      _ = (2 * M + 12 * P) * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- **(eq:monopole) for a half centre at a full cut**, with constants in terms of `d`. -/
theorem logPoleHomogeneousField_full_traces (hcentre : t.val = filledDoublingA d) {L : ℝ} (ht : t.val ≤ filledDoublingT d + L)
    (t1 : Ici (filledDoublingA d)) (θ1 : ℝ) (hfar : filledDoublingA d + 7 ≤ t1.val) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    FullCutTraces α d t1.val θ1 R (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1)
      (fun _ => -logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0 (t1, (θ1 : AddCircle (2 * Real.pi)))) (fun _ => 0)
      ((256 * (1 + 2 * Real.exp 2) + 1) * (320 * (512 * (4000 * (logPoleJetBound δ L d hα1.le +
        logPoleRegularRate δ L d t.val (t1.val + 3) hα1.le)))) * (R * (1 + |Real.log R|) ^ 3)) := by
  have hk := filledDoublingScale_pos hd0.le hd t1.property
  have hklo := filledDoublingScale_ge_half hd0.le hd t1.property
  have hM : 0 ≤ logPoleJetBound δ L d hα1.le := logPoleJetBound_nonneg hα1 hδ hδ1 L d
  have hP : 0 ≤ logPoleRegularRate δ L d t.val (t1.val + 3) hα1.le := logPoleRegularRate_nonneg _ _ _ _ _ _
  have hRY : 0 ≤ R * (1 + |Real.log R|) ^ 3 := by positivity
  have hsmall : R / filledDoublingScale d t1.val ≤ 2 := by
    rw [div_le_iff₀ hk]
    linarith
  have hest := logPoleCorrection_near_regularValue_at hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht t1 θ1 hR hR1
  rw [logPoleCorrectionJet_of_mem hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1] at hest
  have hpatch := filledPhysicalScaledPatch_local_le hk hklo hR t1 θ1 hα hα1.le _
    (filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le _ _
      (logPoleFilledCorrection_robin hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1))
    (mul_nonneg (by positivity) hRY) (mul_nonneg (by positivity) hRY) hest.1 hest.2
  have h1 := (correction_full_cut_traces_of_patch hd0.le hd hα1.le hδ.le hδ1.le _ _ t1 θ1 hR hR1 (by linarith) hpatch).smul_congr
    (b := -1) (p := logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1) fun θ => by
      have hq : t.val + 4 < (filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val, θ1) θ R).1 := by
        have h2 := cut_height_abs_le hk hR.le t1.val θ1 θ
        have h3 := (abs_le.mp h2).1
        linarith
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with q hq
      unfold logPoleHomogeneousField
      rw [logPolePhysicalPeriodizedSeed_far hd0.le hd t θ0 q hq.le, zero_sub, neg_one_mul]
      rfl
  simp only [neg_one_mul, mul_zero, neg_zero, abs_neg, abs_one, one_mul] at h1
  refine h1.mono ?_
  have h9 := mul_nonneg hM hRY
  have h10 := mul_nonneg hP hRY
  rw [mul_assoc (256 * (1 + 2 * Real.exp 2) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

end

/-- The constants at a full centre are at most a power of `1 + |log R|`. -/
theorem logPole_constants_full_le {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ D L : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hD : 1 ≤ D) (hL : 0 ≤ L) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {d Y t1 : ℝ}, FilledPole d → d ≤ 1 / 2 → 1 ≤ Y → 1 / |d| ≤ D * Y →
      filledDoublingA d ≤ t1 → t1 ≤ filledDoublingT d + L →
      logPoleJetBound δ (L + 1) d hα1.le + logPoleRegularRate δ (L + 1) d (filledDoublingA d) (t1 + 3) hα1.le ≤ K * Y ^ 44 := by
  set J := 256 * (8 * filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ (L + 1)) * logPoleEnvelope hα1.le with hJ
  set P := 8 * stripRatePolynomialConstant α δ (L + 1) * (10 * D + (L + 1) + 4) * D ^ 41 with hP
  set N := |logPoleDifferenceNorm hα1.le| with hN
  refine ⟨|J| * D ^ 41 + |P| * N, by positivity, ?_⟩
  intro d Y t1 hd0 hd hY hdY hta ht1
  have hX0 : 0 ≤ 1 / |d| := by positivity
  have hY44 : Y ^ 41 ≤ Y ^ 44 := pow_le_pow_right₀ hY (by norm_num)
  have h1 : logPoleJetBound δ (L + 1) d hα1.le ≤ |J| * D ^ 41 * Y ^ 44 := by
    have e : logPoleJetBound δ (L + 1) d hα1.le = J * (1 / |d|) ^ 41 := by
      rw [hJ]
      unfold logPoleJetBound
      ring
    rw [e]
    calc _ ≤ |J| * (D * Y) ^ 41 :=
          mul_le_mul (le_abs_self J) (pow_le_pow_left₀ hX0 hdY 41) (by positivity) (abs_nonneg _)
      _ = |J| * D ^ 41 * Y ^ 41 := by ring
      _ ≤ _ := by gcongr
  have h2 : logPoleRegularRate δ (L + 1) d (filledDoublingA d) (t1 + 3) hα1.le ≤ |P| * N * Y ^ 44 := by
    have hAT := doublingA_le_T hd0 hd
    have hn : 0 ≤ logPoleDifferenceNorm hα1.le := logPoleDifferenceNorm_nonneg hα hα1.le
    have h3 := gradient_constant_le_full hα hδ hδ1 (by linarith : 0 ≤ L + 1) hD hd0 hd hY hdY hn le_rfl
      (by linarith : filledDoublingA d ≤ filledDoublingT d + (L + 1)) (u := t1 + 3) ⟨by linarith, by linarith⟩
    have h4 := logPoleRegularRate_nonneg δ (L + 1) d (filledDoublingA d) (t1 + 3) hα1.le
    change 4 * logPoleRegularRate δ (L + 1) d (filledDoublingA d) (t1 + 3) hα1.le * Y ^ 2 ≤ _ at h3
    have h5 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have h6 := mul_le_mul_of_nonneg_left h5 h4
    have h7 : P * Y ^ 44 * logPoleDifferenceNorm hα1.le ≤ |P| * N * Y ^ 44 := by
      rw [hN, abs_of_nonneg hn]
      have := mul_le_mul_of_nonneg_right (le_abs_self P) (by positivity : 0 ≤ Y ^ 44 * logPoleDifferenceNorm hα1.le)
      linarith
    nlinarith
  linarith

/-- **(eq:monopole) for the half centres at the full cuts**, with constants independent of `d`. -/
theorem boundaryMonopole_full_traces {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ D L : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hD : 1 ≤ D) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (θ0 : ℝ) (t1 : Ici (filledDoublingA d)) (θ1 : ℝ),
      filledDoublingA d + 7 ≤ t1.val → t1.val ≤ filledDoublingT d + L → ∀ {R : ℝ} (hR : 0 < R) (hR1 : R < 1),
      1 / |d| ≤ D * (1 + |Real.log R|) →
      FullCutTraces α d t1.val θ1 R (boundaryMonopole hd0 hd hα hα1 hδ hδ1 θ0 hR hR1)
        (fun _ => -logPoleRegularValue hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 (t1, (θ1 : AddCircle (2 * Real.pi))))
        (fun _ => 0) (B * (R * (1 + |Real.log R|) ^ 47)) := by
  refine (logPole_constants_full_le hα hα1 hδ hδ1 hD hL).elim fun K h => ?_
  have hK := h.1
  refine ⟨(256 * (1 + 2 * Real.exp 2) + 1) * (320 * (512 * (4000 * K))), by positivity, ?_⟩
  intro d hd0 hd θ0 t1 θ1 hfar htL R hR hR1 hdY
  have hAT := doublingA_le_T hd0 hd
  have h1 := h.2 hd0 hd (le_add_of_nonneg_right (abs_nonneg (Real.log R))) hdY t1.property htL
  refine (logPoleHomogeneousField_full_traces hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) θ0 rfl (L := L + 1)
    (by change filledDoublingA d ≤ _; linarith) t1 θ1 hfar hR hR1.le).mono ?_
  have h2 : 0 ≤ R * (1 + |Real.log R|) ^ 3 := by positivity
  calc _ ≤ (256 * (1 + 2 * Real.exp 2) + 1) * (320 * (512 * (4000 * (K * (1 + |Real.log R|) ^ 44)))) *
        (R * (1 + |Real.log R|) ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ h2
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = _ := by ring


end Steklov.Realization.Analytic
