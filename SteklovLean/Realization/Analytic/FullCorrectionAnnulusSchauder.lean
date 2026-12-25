module

public import SteklovLean.Realization.Analytic.FullBoundaryResidualCLM
public import SteklovLean.Realization.Analytic.HalfCorrectionAnnulusSchauder
public import SteklovLean.Realization.Analytic.InteriorSourceStripBound

@[expose] public section

/-! For lem:lift, full centres `(t, θ₀)` with `4 ≤ k(t) (t - a)`: the correction of the canonical lift as a bounded
linear map of the data, its equation and Neumann condition, the crude polynomial norm, the logarithmic bounds for the
value and the gradient, and the scaled `C^{2,α}` estimate on the annuli around the centre. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_c976c267_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hfar : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d))
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

def fullBoundaryCompactResidualCLM : CircleMeanZeroC2Jet α →L[ℝ] CompactFourSource α :=
  (fullBoundaryResidualCLM hd0.le hd t θ0 hfar hR hR1 hα hα1).codRestrict
    (compactFourSourceSubmodule α) (fun f =>
      (fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfar hR hR1 hα hα1 f).2.2.2.1)

/-- **The correction of the canonical lift from a full centre**, a bounded linear map of the data. -/
def fullBoundaryCorrectionCLM : CircleMeanZeroC2Jet α →L[ℝ] ℝ × FilledC2HolderJet (filledDoublingA d) α :=
  (filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0).comp
    (fullBoundaryCompactResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1)

theorem fullBoundaryCorrectionCLM_spec (f : CircleMeanZeroC2Jet α) :
    filledPeriodizedCorrectionSpec (δ := δ) hd0 hd hα1 t θ0
      (fullBoundaryCompactResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1 f)
      (fullBoundaryCorrectionCLM hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f) :=
  filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 _

theorem fullBoundaryCompactResidual_integrable (f : CircleMeanZeroC2Jet α) :
    Integrable (fun z : ℂ => |values (fullBoundaryCompactResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1 f).val z|)
      volume := by
  have hc := (fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfar hR hR1 hα hα1 f).2.2.2.2.1
  simpa only [Real.norm_eq_abs] using
    ((values (fullBoundaryCompactResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1 f).val).continuous.integrable_of_hasCompactSupport
      hc).norm

theorem fullBoundaryCompactResidual_mass_le (f : CircleMeanZeroC2Jet α) :
    (∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0),
      |values (fullBoundaryCompactResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1 f).val z| ∂volume) ≤
      Real.pi * holeResidualSharpCompactConstant α * R * ‖f‖ +
        (2 + |Real.log R| / Real.log 2) * (4 * Real.pi * holeGlobalMetricResidualConstant α * R * ‖f‖) := by
  have h := fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfar hR hR1 hα hα1 f
  exact holeResidual_end_mass_le hd0.le hd t θ0 hR hR1 hα hα1 f.val
    (circleMeanZeroC2Jet_integral_zero f) _ h.1 h.2.2.2.2.2.2.1 h.2.2.1

theorem fullBoundaryCorrectionCLM_polynomial_norm_le (ht : t.val ≤ filledDoublingT d + L)
    (f : CircleMeanZeroC2Jet α) :
    |(fullBoundaryCorrectionCLM hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f).1| +
      ‖(fullBoundaryCorrectionCLM hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f).2‖ ≤
      filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ) := by
  have hS := (fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfar hR hR1 hα hα1 f).2.2.2.2.2.1
  have hK : 0 ≤ filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 :=
    mul_nonneg (filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L) (by positivity)
  exact (filledPeriodizedCorrectionCLM_polynomial_norm_le hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 ht
    (fullBoundaryCompactResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1 f)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS hK) (Real.rpow_nonneg hR.le _))

/-- The correction of the canonical lift as a jet on the closed sheet. -/
def fullCorrectionJet (f : CircleMeanZeroC2Jet α) : FilledC2HolderJet (filledDoublingA d) α :=
  let z := fullBoundaryCorrectionCLM hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f
  filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2

theorem fullCorrectionJet_neumann (f : CircleMeanZeroC2Jet α) (φ : AddCircle (2 * Real.pi)) :
    filledJetRobinValue 0 (fullCorrectionJet hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f) φ = 0 :=
  filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le _ _
    (fullBoundaryCorrectionCLM_spec hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f).2.1 φ

/-- The crude polynomial bound for the whole jet. -/
theorem norm_fullCorrectionJet_le (ht : t.val ≤ filledDoublingT d + L) (f : CircleMeanZeroC2Jet α) :
    ‖fullCorrectionJet hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f‖ ≤
      128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ)) := by
  have h1 := fullBoundaryCorrectionCLM_polynomial_norm_le hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 ht f
  set z := fullBoundaryCorrectionCLM hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f with hz
  have h2 := norm_filledNativeCorrectionC2Jet_le hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2
  have hΩ := filledOmegaC2JetBound_nonneg
  refine h2.trans ?_
  calc 8 * filledOmegaC2JetBound * (|z.1| + 16 * ‖z.2‖)
      ≤ 8 * filledOmegaC2JetBound * (16 * (|z.1| + ‖z.2‖)) := by
        gcongr
        linarith [abs_nonneg z.1]
    _ = 128 * filledOmegaC2JetBound * (|z.1| + ‖z.2‖) := by ring
    _ ≤ _ := by gcongr

/-- The correction and its first derivatives on `t ≤ b` are bounded by logarithms of `R`. -/
theorem fullCorrectionJet_first_bounds (ht : t.val ≤ filledDoublingT d + L) (f : CircleMeanZeroC2Jet α)
    (b : ℝ) (p : FilledCylinder (filledDoublingA d)) (hp : p.1.val ≤ b) :
    let J := fullCorrectionJet hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f
    let P := holeGlobalNativeStripLogRateConstant α δ L d t.val b ‖f‖
    |values (J.val 0) p| ≤ P * R * (1 + |Real.log R|) ^ 2 ∧
    |values (J.val 1) p| ≤ 4 * P * (1 + |Real.log R|) ^ 2 ∧
    |values (J.val 2) p| ≤ 4 * P * (1 + |Real.log R|) ^ 2 := by
  intro J P
  let q := fullBoundaryCompactResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1 f
  let G := filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q
  let z := fullBoundaryCorrectionCLM hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f
  have hq := fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfar hR hR1 hα hα1 f
  have hc := fullBoundaryCorrectionCLM_spec hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f
  have hG : ∀ p, values G p = Real.exp (δ * p.1.val) * filledNativeToCylinderFactor d p.1.val *
      filledPhysicalPeriodizedForcing t θ0 q.val p :=
    filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q
  have hglobal : ∀ p : FilledCylinder (filledDoublingA d), |filledWeightedEndValue δ z.1 z.2 p| ≤
      holeGlobalCorrectionValueBound α d t.val p.1.val R ‖f‖ := by
    intro p
    exact filledPeriodizedCorrection_global_value_bound hd0 hd hδ hδ1 hα hα1 t θ0 q.val
      (fullBoundaryCompactResidual_integrable hd0 hd t θ0 hfar hR hR1 hα hα1 f) hR
      (holeResidualSharpCompactConstant_nonneg hα) (norm_nonneg f) hq.2.2.2.2.2.2.1 q.property
      hq.2.2.1 (fullBoundaryCompactResidual_mass_le hd0 hd t θ0 hfar hR hR1 hα hα1 f) G hG z.2
      (fun p _ => hc.1 p) hc.2.1 p
  have hpatch := filledPeriodizedCorrection_global_native_strip_C2_bound hd0 hd hδ hδ1 hα hα1 t θ0
    f.val hR hR1 ht q.val q.property G hG z.2 hc.2.2.2 hq.2.2.2.2.2.1 hglobal
    {p | p.1.val ≤ b} (fun p hp => hp) (h := R / 4) (by positivity) le_rfl
  exact filledScaledPatch_log_bounds J _ hR hpatch le_rfl hp

/-- The source of the correction, multiplied by `r²`, on strips around its own full centre. -/
theorem fullCorrectionJet_strip_source (f : CircleMeanZeroC2Jet α) {a : ℝ} (ha : 0 ≤ a)
    (hka : filledDoublingScale d t.val * Real.exp (-a) ≤ 1) (l l' : ℝ) :
    ‖sourceRestriction (filledRadialStrip a l l') (sourceProduct (logPolarSquare ha hα1.le)
      (centrePull (filledDoublingA d) t.val θ0 ha
        (nativeCorrectionSource hd0.le hd hα1.le
          (fullCorrectionJet hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f))))‖ ≤
      8064 * ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖) := by
  let q := fullBoundaryCompactResidualCLM hd0 hd t θ0 hfar hR hR1 hα hα1 f
  have hq := fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfar hR hR1 hα hα1 f
  have hc := fullBoundaryCorrectionCLM_spec hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f
  have hS := holeResidualSharpCompactConstant_nonneg hα
  have hM := holeGlobalMetricResidualConstant_nonneg hα
  have hn : 0 ≤ ‖f‖ := norm_nonneg f
  have hk0 := filledDoublingScale_pos hd0.le hd t.property
  have hin : Real.exp (-a) ≤ t.val - filledDoublingA d :=
    le_of_mul_le_mul_left (hka.trans (by linarith)) hk0
  refine periodizedSource_interior_strip_bound hd0.le hd t θ0 hα1.le hR q.val hq.2.2.2.2.2.2.2.2
    ?_ ?_ _ (nativeCorrectionSource_values hd0.le hd hα1.le hδ.le hδ1.le _ _ _ hc.1) ha hka hin l l'
  · exact (cut_scale_arithmetic hR hS hM hn hq.2.2.2.2.2.1).1
  · exact fun s => (hq.2.2.2.2.2.2.2.1 s).trans
      (cut_scale_arithmetic hR hS hM hn hq.2.2.2.2.2.1).2

end

/-- **The correction of the canonical lift on annuli around its full centre.** As for a half centre, in log-polar
coordinates `x = -log r` on the sheet, `x ≥ a + 5n` with `k(t) e^{-a} ≤ 1`; `Λ` depends only on `α`. -/
theorem fullCorrection_annulus_schauder {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hfar : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hR : 0 < R)
      (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1), t.val ≤ filledDoublingT d + L →
      ∀ {a : ℝ} (ha : 0 ≤ a), filledDoublingScale d t.val * Real.exp (-a) ≤ 1 →
      ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ},
      let J := fullCorrectionJet hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f
      let hB := fullCorrectionJet_neumann hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f
      0 < T → T ≤ K →
      4 * holeGlobalNativeStripLogRateConstant α δ L d t.val (t.val + 1) ‖f‖ *
        (1 + |Real.log R|) ^ 2 ≤ T →
      8064 * ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ n : ℕ, (α : ℝ) ^ n * Real.log (K / T) ≤ 1 →
      ∀ x : Ici a, a + 5 * (n : ℝ) ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size ((reflectedDiskJet hα J hB t.val θ0 a).jet ha hα1.le) x φ ≤ Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := nativeCorrection_centre_schauder hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ R L hd0 hd t θ0 hfar hR hR1 hδ hδ1 ht a ha hka f T K J hB hT hTK hP hS hK n hn x hx φ
  have hb := fullCorrectionJet_first_bounds hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 ht f (t.val + 1)
  have hP0 := holeGlobalNativeStripLogRateConstant_nonneg α δ L d t.val (t.val + 1) ‖f‖
  set P := holeGlobalNativeStripLogRateConstant α δ L d t.val (t.val + 1) ‖f‖ with hPdef
  have h0 : P * R * (1 + |Real.log R|) ^ 2 ≤ T := by
    refine le_trans ?_ hP
    have h1 : 0 ≤ P * (1 + |Real.log R|) ^ 2 := by positivity
    nlinarith
  exact h hd0.le hd hδ.le hδ1.le _ _
    (fullBoundaryCorrectionCLM_spec hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f).2.1
    t.val θ0 t.property ha hT hTK
    ((mul_le_mul_of_nonneg_left (norm_fullCorrectionJet_le hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 ht f)
      (by norm_num)).trans hK)
    (fun p hp => (hb p hp).1.trans h0) (fun p hp => (hb p hp).2.1.trans hP)
    (fun p hp => (hb p hp).2.2.trans hP)
    (fun x _ => (fullCorrectionJet_strip_source hd0 hd t θ0 hfar hR hR1 hα hα1 hδ hδ1 f ha hka _ _).trans hS)
    n hn x hx φ


end Steklov.Realization.Analytic
