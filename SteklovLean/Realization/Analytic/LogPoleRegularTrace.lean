module

public import SteklovLean.Realization.Analytic.FilledBoundaryCircleLocalTrace
public import SteklovLean.Realization.Analytic.LogPoleCompatibleHalfTraces
public import SteklovLean.Realization.Analytic.LogPoleRegularValue

@[expose] public section

/-! (eq:monopole) for half centres, analytic part. On the cut of radius `R` around any boundary centre `θ1`, the value
trace of the correction of the logarithmic field minus the regular value `K` at that centre, and its radial trace, are at
most a constant times `R (1 + |log R|)³`. The constant is explicit in terms of `d`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_e270c26b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Every coordinate of a jet is bounded by its norm. -/
theorem abs_filledC2HolderJet_values_le {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) (i : Fin 6)
    (p : FilledCylinder a) : |values (U.val i) p| ≤ ‖U‖ := by
  have h1 : ‖values (U.val i)‖ ≤ ‖U.val i‖ := by rw [norm_source_eq]; exact le_max_left _ _
  exact ((values (U.val i)).norm_coe_le_norm p).trans (h1.trans (norm_filledC2HolderJet_coordinate_le U i))

/-- Oscillation of a jet near a boundary point in terms of its first derivatives. -/
theorem abs_filledC2HolderJet_sub_boundary_le {a r G : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) (hr : 0 ≤ r)
    (h1 : ∀ p : FilledCylinder a, p.1.val ≤ a + r → |values (U.val 1) p| ≤ G)
    (h2 : ∀ p : FilledCylinder a, p.1.val ≤ a + r → |values (U.val 2) p| ≤ G)
    (s : Ici a) (hs : s.val ≤ a + r) (θ1 y : ℝ) (hy : |y - θ1| ≤ r) :
    |values (U.val 0) (s, (y : AddCircle (2 * Real.pi))) -
      values (U.val 0) ((⟨a, le_refl a⟩ : Ici a), (θ1 : AddCircle (2 * Real.pi)))| ≤ 2 * r * G := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (h1 (s, 0) hs)
  have ha : |values (U.val 0) (s, (y : AddCircle (2 * Real.pi))) -
      values (U.val 0) ((⟨a, le_refl a⟩ : Ici a), (y : AddCircle (2 * Real.pi)))| ≤ G * r := by
    have h := (convex_Icc a (a + r)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := G)
      (f := fun x => values (U.val 0) (halfLineRetraction a x, (y : AddCircle (2 * Real.pi))))
      (f' := fun x => values (U.val 1) (halfLineRetraction a x, (y : AddCircle (2 * Real.pi))))
      (fun x hx => by
        have h := (filledC2HolderJet_radial_derivative U 0 ⟨x, hx.1⟩ (y : AddCircle (2 * Real.pi))).mono
          (Icc_subset_Ici_self : Icc a (a + r) ⊆ Ici a)
        have hx' : halfLineRetraction a x = (⟨x, hx.1⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx.1)
        change HasDerivWithinAt _ (values (U.val 1) (halfLineRetraction a x, _)) _ _
        rw [hx']
        exact h)
      (fun x hx => by
        have hx' : halfLineRetraction a x = (⟨x, hx.1⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx.1)
        change |values (U.val 1) (halfLineRetraction a x, _)| ≤ G
        rw [hx']
        exact h1 _ hx.2)
      (left_mem_Icc.mpr (by linarith)) (⟨s.property, hs⟩ : s.val ∈ Icc a (a + r))
    have hs' : halfLineRetraction a s.val = s := Subtype.ext (halfLineRetraction_eq s.property)
    have ha' : halfLineRetraction a a = (⟨a, le_refl a⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq le_rfl)
    simp only [hs', ha', Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hG)
    rw [abs_of_nonneg (sub_nonneg.mpr s.property)]
    linarith
  have hb : |values (U.val 0) ((⟨a, le_refl a⟩ : Ici a), (y : AddCircle (2 * Real.pi))) -
      values (U.val 0) ((⟨a, le_refl a⟩ : Ici a), (θ1 : AddCircle (2 * Real.pi)))| ≤ G * r := by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := G) (s := (univ : Set ℝ))
      (f := fun x : ℝ => values (U.val 0) ((⟨a, le_refl a⟩ : Ici a), (x : AddCircle (2 * Real.pi))))
      (f' := fun x : ℝ => values (U.val 2) ((⟨a, le_refl a⟩ : Ici a), (x : AddCircle (2 * Real.pi))))
      (fun x _ => (filledC2HolderJet_angular_derivative U 0 ⟨a, le_refl a⟩ x).hasDerivWithinAt)
      (fun x _ => h2 _ (by change a ≤ a + r; linarith)) (mem_univ θ1) (mem_univ y)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left hy hG)
  calc _ ≤ _ := abs_sub_le _ (values (U.val 0) ((⟨a, le_refl a⟩ : Ici a), (y : AddCircle (2 * Real.pi)))) _
    _ ≤ G * r + G * r := add_le_add ha hb
    _ = 2 * r * G := by ring

/-- The bound for the jet of the correction at cut radius one. -/
def logPoleJetBound (δ L d : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ :=
  256 * (8 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41)) * logPoleEnvelope hα1

section
variable {d δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ)

include hδ hδ1 in
theorem logPoleJetBound_nonneg (L d : ℝ) : 0 ≤ logPoleJetBound δ L d hα1.le := by
  have h1 := filledOmegaC2JetBound_nonneg
  have h2 := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
  have h3 := logPoleEnvelope_nonneg hα1.le
  unfold logPoleJetBound
  positivity

/-- The norm of the correction in terms of the scaled norm of its source. -/
theorem logPoleCorrectionJet_norm_le {L : ℝ} (ht : t.val ≤ filledDoublingT d + L) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ‖logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R‖ ≤
      16 * (8 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41)) *
        sourceScaledHolderNorm R (logPoleContinuedMetricResidualSource hd0.le hd hα1.le t hR hR1) / R ^ (α : ℝ) := by
  rw [logPoleCorrectionJet_of_mem hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1]
  set q := logPoleCompactMetricResidual hd0.le hd hα1.le t hR hR1
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  set z := filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hpoly := filledPeriodizedCorrection_polynomial_norm_bound hd0 hd hδ hδ1 hα1.le t ht θ0 hR hR1 q.val q.property
    (filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q)
    (filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q) z.2 hc.2.2.2
  have hO := filledOmegaC2JetBound_nonneg
  calc ‖filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2‖
      ≤ 8 * filledOmegaC2JetBound * (|z.1| + 16 * ‖z.2‖) :=
        norm_filledNativeCorrectionC2Jet_le hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2
    _ ≤ 8 * filledOmegaC2JetBound * (16 * (|z.1| + ‖z.2‖)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg z.1]) (by positivity)
    _ ≤ 8 * filledOmegaC2JetBound * (16 * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
          sourceScaledHolderNorm R q.val / R ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by norm_num)) (by positivity)
    _ = _ := by
        change _ = 16 * (8 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41)) *
          sourceScaledHolderNorm R q.val / R ^ (α : ℝ)
        ring

theorem scaledNorm_logPoleSource_le {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    sourceScaledHolderNorm R (logPoleContinuedMetricResidualSource hd0.le hd hα1.le t hR hR1) ≤
      (16 * logPoleEnvelope hα1.le / R) * 1 :=
  (scaledNorm_logPoleContinuedMetricResidualSource_le hd0.le hd hα1.le t hR hR1).trans_eq
    (by unfold logPoleEnvelope; ring)

theorem logPoleCorrectionJet_one_norm_le {L : ℝ} (ht : t.val ≤ filledDoublingT d + L) :
    ‖logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 1‖ ≤ logPoleJetBound δ L d hα1.le := by
  have h1 := logPoleCorrectionJet_norm_le hd0 hd hα hα1 hδ hδ1 t θ0 ht one_pos le_rfl
  have h2 := scaledNorm_logPoleSource_le hd0 hd hα1 t one_pos le_rfl
  have hO := filledOmegaC2JetBound_nonneg
  have hP := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
  rw [Real.one_rpow, div_one] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  unfold logPoleJetBound
  ring

theorem logPoleCorrectionJet_scaled_norm_le {L : ℝ} (ht : t.val ≤ filledDoublingT d + L) {R h : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) (hh : 0 < h) (hhR : h ≤ R / 4) :
    ‖logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R‖ * h ^ 2 * (2 * h) ^ (α : ℝ) ≤ logPoleJetBound δ L d hα1.le * R := by
  have hO := filledOmegaC2JetBound_nonneg
  have hP := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
  have hE := logPoleEnvelope_nonneg hα1.le
  have hS : 0 ≤ sourceScaledHolderNorm R (logPoleContinuedMetricResidualSource hd0.le hd hα1.le t hR hR1) := by
    rw [sourceScaledHolderNorm_eq]; positivity
  have h1 := scaled_forward_holder_coefficient_bound hR hh.le hhR α.property (norm_nonneg _) (by positivity) hS
    (logPoleCorrectionJet_norm_le hd0 hd hα hα1 hδ hδ1 t θ0 ht hR hR1)
    (scaledNorm_logPoleSource_le hd0 hd hα1 t hR hR1)
  have h2 := logPoleJetBound_nonneg (δ := δ) hα1 hδ hδ1 L d
  have h3 : 8 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41) *
      (16 * logPoleEnvelope hα1.le) * R * 1 = logPoleJetBound δ L d hα1.le * R / 16 := by
    unfold logPoleJetBound; ring
  rw [h3] at h1
  exact h1.trans (div_le_self (mul_nonneg h2 hR.le) (by norm_num))

/-- The regular value is bounded by the constants of the correction. -/
theorem abs_logPoleRegularValue_le (hcentre : t.val = filledDoublingA d) {L : ℝ} (ht : t.val ≤ filledDoublingT d + L)
    {b : ℝ} (p : FilledCylinder (filledDoublingA d)) (hp : p.1.val ≤ b) :
    |logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0 p| ≤
      logPoleJetBound δ L d hα1.le + 12 * logPoleRegularRate δ L d t.val b hα1.le := by
  have h1 := abs_logPoleCorrectionJet_sub_regularValue_le hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht p hp one_pos le_rfl
  have h2 := (abs_filledC2HolderJet_values_le (logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 1) 0 p).trans
    (logPoleCorrectionJet_one_norm_le hd0 hd hα hα1 hδ hδ1 t θ0 ht)
  rw [Real.log_one, abs_zero, add_zero, one_pow, mul_one, mul_one] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The two estimates behind the traces: the correction is close to its regular value near the boundary centre `θ1`, and
the scaled norm of the difference is small. -/
theorem logPoleCorrection_near_regularValue (hcentre : t.val = filledDoublingA d) {L : ℝ}
    (ht : t.val ≤ filledDoublingT d + L) (θ1 : ℝ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    let E := logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R
    let K := logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0
      ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ1 : AddCircle (2 * Real.pi)))
    let M := logPoleJetBound δ L d hα1.le
    let P := logPoleRegularRate δ L d t.val (filledDoublingA d + 3) hα1.le
    (∀ s : Ici (filledDoublingA d), s.val ≤ filledDoublingA d + 3 * R → ∀ y : ℝ, |y - θ1| ≤ 3 * R →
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
  have h3R : 3 * R ≤ 3 := by linarith
  have hM1 := logPoleCorrectionJet_one_norm_le hd0 hd hα hα1 hδ hδ1 t θ0 ht
  have hgrad (p : FilledCylinder (filledDoublingA d)) (hp : p.1.val ≤ filledDoublingA d + 3 * R) :
      |values (E.val 1) p| ≤ (M + 12 * P) * Y ^ 3 ∧ |values (E.val 2) p| ≤ (M + 12 * P) * Y ^ 3 := by
    have h := logPoleCorrectionJet_gradient_le hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht
      (b := filledDoublingA d + 3) p (by linarith) hR hR1
    have h1 := (abs_filledC2HolderJet_values_le (logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 1) 1 p).trans hM1
    have h2 := (abs_filledC2HolderJet_values_le (logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 1) 2 p).trans hM1
    have h3 : M ≤ M * Y ^ 3 := le_mul_of_one_le_right hM hY3
    constructor
    · exact h.1.trans (by rw [add_mul]; linarith)
    · exact h.2.trans (by rw [add_mul]; linarith)
  have hK := abs_logPoleRegularValue_le hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht (b := filledDoublingA d + 3)
    ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ1 : AddCircle (2 * Real.pi)))
    (by change filledDoublingA d ≤ filledDoublingA d + 3; linarith)
  have hcentreValue := abs_logPoleCorrectionJet_sub_regularValue_le hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht
    (b := filledDoublingA d + 3)
    ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ1 : AddCircle (2 * Real.pi)))
    (by change filledDoublingA d ≤ filledDoublingA d + 3; linarith) hR hR1
  have hRY : 0 ≤ R * Y ^ 3 := by positivity
  have hv : ∀ s : Ici (filledDoublingA d), s.val ≤ filledDoublingA d + 3 * R → ∀ y : ℝ, |y - θ1| ≤ 3 * R →
      |values (E.val 0) (s, (y : AddCircle (2 * Real.pi))) - K| ≤ (6 * M + 84 * P) * (R * Y ^ 3) := by
    intro s hs y hy
    have h1 := abs_filledC2HolderJet_sub_boundary_le E (by positivity : 0 ≤ 3 * R) (fun p hp => (hgrad p hp).1)
      (fun p hp => (hgrad p hp).2) s hs θ1 y hy
    have h2 := (abs_sub_le (values (E.val 0) (s, (y : AddCircle (2 * Real.pi)))) _ K).trans (add_le_add h1 hcentreValue)
    have h3 : 12 * P * (R * Y ^ 2) ≤ 12 * P * (R * Y ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY23 hR.le) (by positivity)
    refine h2.trans ((add_le_add (le_refl _) h3).trans_eq ?_)
    ring
  have hjet : ∀ h : ℝ, 0 < h → h ≤ R / 4 →
      ‖E - filledCylinderConstantC2Jet (filledDoublingA d) α K‖ * h ^ 2 * (2 * h) ^ (α : ℝ) ≤
        (2 * M + 12 * P) * (R * Y ^ 3) := by
    intro h hh hhR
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
  exact ⟨hv, hjet⟩

/-- **(eq:monopole), half centres, error terms.** On the cut of radius `R` around the boundary centre `θ1`, the value trace
of the correction minus its regular value at the centre, and the radial trace, are `O*(R)`. -/
theorem logPoleCorrection_trace_sub_regularValue_le (hcentre : t.val = filledDoublingA d) {L : ℝ}
    (ht : t.val ≤ filledDoublingT d + L) {k : ℝ} (hk : 0 < k) (hklo : 1 / 2 ≤ k) (θ1 : ℝ) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) :
    let z := logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1
    let hB := logPoleFilledCorrection_robin hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1
    let K := logPoleRegularValue hd0 hd hα hα1 hδ hδ1 t θ0
      ((⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)), (θ1 : AddCircle (2 * Real.pi)))
    ‖filledNativeBoundaryCircleValueJet hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hB hk hklo hR.le hR1 θ1 -
          circleC2ConstantJet α K‖ +
        ‖filledNativeBoundaryCircleNormalJet hd0.le hd hα hα1.le hδ.le hδ1.le z.1 z.2 hB hk hklo hR.le hR1 θ1‖ ≤
      320 * (512 * (4000 * (logPoleJetBound δ L d hα1.le +
        logPoleRegularRate δ L d t.val (filledDoublingA d + 3) hα1.le))) * (R * (1 + |Real.log R|) ^ 3) := by
  intro z hB K
  set E := filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2 with hEdef
  have hE : logPoleCorrectionJet hd0 hd hα hα1 hδ hδ1 t θ0 R = E :=
    logPoleCorrectionJet_of_mem hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1
  set M := logPoleJetBound δ L d hα1.le with hMdef
  set P := logPoleRegularRate δ L d t.val (filledDoublingA d + 3) hα1.le with hPdef
  set Y := 1 + |Real.log R| with hYdef
  have hM : 0 ≤ M := logPoleJetBound_nonneg hα1 hδ hδ1 L d
  have hP : 0 ≤ P := logPoleRegularRate_nonneg _ _ _ _ _ _
  have hRY : 0 ≤ R * Y ^ 3 := by positivity
  have hest := logPoleCorrection_near_regularValue hd0 hd hα hα1 hδ hδ1 t θ0 hcentre ht θ1 hR hR1
  rw [hE] at hest
  obtain ⟨hv, hjet⟩ := hest
  have hfinal := filledBoundaryCircleJets_sub_constant_norm_le hk hklo hR hR1 θ1 hα hα1.le E
    (filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2 hB)
    (mul_nonneg (by positivity) hRY) (mul_nonneg (by positivity) hRY) hv hjet
  refine (show _ ≤ _ from hfinal).trans ?_
  have h7 : 25 * ((6 * M + 84 * P) * (R * Y ^ 3)) + 130 * ((2 * M + 12 * P) * (R * Y ^ 3)) ≤
      4000 * (M + P) * (R * Y ^ 3) := by nlinarith [mul_nonneg hM hRY, mul_nonneg hP hRY]
  linarith

end


end Steklov.Realization.Analytic
