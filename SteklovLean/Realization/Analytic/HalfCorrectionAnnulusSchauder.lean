module

public import SteklovLean.Realization.Analytic.FilledCorrectionGlobalNativeStripPatch
public import SteklovLean.Realization.Analytic.FilledCorrectionGlobalPotentialBound
public import SteklovLean.Realization.Analytic.FilledNativeCorrectionJetEquation
public import SteklovLean.Realization.Analytic.FilledPatchFirstBounds
public import SteklovLean.Realization.Analytic.FilledSourceStripBound
public import SteklovLean.Realization.Analytic.HalfBoundaryCanonicalResidualEstimates
public import SteklovLean.Realization.Analytic.HalfBoundaryCorrectionPolynomial

@[expose] public section

/-! For lem:lift: the scaled `C^{2,α}` estimate for the correction of the canonical lift from a half
centre, on the annuli around that centre. The bound `T` is of order `(1 + |log R|)² ‖f‖`; the crude norm
of the correction, which contains `R^{-1-α}`, enters only through the number `k` of excluded strips. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_dd8e15a6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem cut_scale_arithmetic {R A B n x : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n)
    (hx : x ≤ A / R * n) : R ^ 2 * x ≤ (A + B) * R * n ∧ B * R * n ≤ (A + B) * R * n := by
  constructor
  · calc R ^ 2 * x ≤ R ^ 2 * (A / R * n) := by gcongr
      _ = A * R * n := by field_simp
      _ ≤ _ := by gcongr; linarith
  · gcongr
    linarith

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val = filledDoublingA d)
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The correction of the canonical lift as a jet on the closed sheet. -/
def halfCorrectionJet (f : CircleMeanZeroC2Jet α) : FilledC2HolderJet (filledDoublingA d) α :=
  let z := halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
  filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2

theorem halfCorrectionJet_neumann (f : CircleMeanZeroC2Jet α) (φ : AddCircle (2 * Real.pi)) :
    filledJetRobinValue 0 (halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) φ = 0 :=
  filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le _ _
    (halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).2.1 φ

/-- The crude polynomial bound for the whole jet. -/
theorem norm_halfCorrectionJet_le (ht : t.val ≤ filledDoublingT d + L) (f : CircleMeanZeroC2Jet α) :
    ‖halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f‖ ≤
      128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ)) := by
  have h1 := halfBoundaryCorrectionCLM_polynomial_norm_le hd0 hd t θ0 hR hR1 hα hα1 hδ hδ1 ht hcentre f
  set z := halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f with hz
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
theorem halfCorrectionJet_first_bounds (ht : t.val ≤ filledDoublingT d + L) (f : CircleMeanZeroC2Jet α)
    (b : ℝ) (p : FilledCylinder (filledDoublingA d)) (hp : p.1.val ≤ b) :
    let J := halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
    let P := holeGlobalNativeStripLogRateConstant α δ L d t.val b ‖f‖
    |values (J.val 0) p| ≤ P * R * (1 + |Real.log R|) ^ 2 ∧
    |values (J.val 1) p| ≤ 4 * P * (1 + |Real.log R|) ^ 2 ∧
    |values (J.val 2) p| ≤ 4 * P * (1 + |Real.log R|) ^ 2 := by
  intro J P
  let q := halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 f
  let G := halfBoundaryForcingCLM (δ := δ) hd0 hd t θ0 hcentre hR hR1 hα hα1 f
  let z := halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
  have hq := halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f
  have hc := halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
  have hG : ∀ p, values G p = Real.exp (δ * p.1.val) * filledNativeToCylinderFactor d p.1.val *
      filledPhysicalPeriodizedForcing t θ0 q.val p :=
    filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q
  have hglobal : ∀ p : FilledCylinder (filledDoublingA d), |filledWeightedEndValue δ z.1 z.2 p| ≤
      holeGlobalCorrectionValueBound α d t.val p.1.val R ‖f‖ := by
    intro p
    exact filledPeriodizedCorrection_global_value_bound hd0 hd hδ hδ1 hα hα1 t θ0 q.val
      (halfBoundaryCompactResidual_integrable hd0 hd t θ0 hcentre hR hR1 hα hα1 f) hR
      (holeResidualSharpCompactConstant_nonneg hα) (norm_nonneg f) hq.2.2.2.2.2.2.1 q.property
      hq.2.2.1 (halfBoundaryCompactResidual_mass_le hd0 hd t θ0 hcentre hR hR1 hα hα1 f) G hG z.2
      (fun p _ => hc.1 p) hc.2.1 p
  have hpatch := filledPeriodizedCorrection_global_native_strip_C2_bound hd0 hd hδ hδ1 hα hα1 t θ0
    f.val hR hR1 ht q.val q.property G hG z.2 hc.2.2.2 hq.2.2.2.2.2.1 hglobal
    {p | p.1.val ≤ b} (fun p hp => hp) (h := R / 4) (by positivity) le_rfl
  exact filledScaledPatch_log_bounds J _ hR hpatch le_rfl hp

/-- The source of the correction, multiplied by `r²`, on strips around its own half centre. -/
theorem halfCorrectionJet_strip_source (f : CircleMeanZeroC2Jet α) {a : ℝ} (ha : 0 ≤ a) (l l' : ℝ) :
    ‖sourceRestriction (filledRadialStrip a l l') (sourceProduct (logPolarSquare ha hα1.le)
      (centrePull (filledDoublingA d) (filledDoublingA d) θ0 ha
        (nativeCorrectionSource hd0.le hd hα1.le
          (halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f))))‖ ≤
      8064 * ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖) := by
  let q := halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 f
  have hq := halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f
  have hc := halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
  have hS := holeResidualSharpCompactConstant_nonneg hα
  have hM := holeGlobalMetricResidualConstant_nonneg hα
  have hn : 0 ≤ ‖f‖ := norm_nonneg f
  refine periodizedSource_strip_bound hd0.le hd t hcentre θ0 hα1.le hR q.val hq.2.2.2.2.2.2.2.2
    ?_ ?_ _ (nativeCorrectionSource_values hd0.le hd hα1.le hδ.le hδ1.le _ _ _ hc.1) ha l l'
  · exact (cut_scale_arithmetic hR hS hM hn hq.2.2.2.2.2.1).1
  · exact fun s => (hq.2.2.2.2.2.2.2.1 s).trans
      (cut_scale_arithmetic hR hS hM hn hq.2.2.2.2.2.1).2

end

/-- **The correction of the canonical lift on annuli around its half centre.** `T` bounds
`4P (1 + |log R|)²`, where `P` is the constant of the logarithmic rate, and the strip norm of the source;
`K` bounds the crude norm. For `-log r ≥ 5k` with `α^k log (K/T) ≤ 1` the unit `C^{2,α}` size of the
correction in log-polar coordinates is at most `Λ T`, and `Λ` depends only on `α`. -/
theorem halfCorrection_annulus_schauder {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d))
      (θ0 : ℝ) (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hδ : 0 < δ)
      (hδ1 : δ < 1), t.val ≤ filledDoublingT d + L → ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ},
      let J := halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
      let hB := halfCorrectionJet_neumann hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
      0 < T → T ≤ K →
      4 * holeGlobalNativeStripLogRateConstant α δ L d t.val (filledDoublingA d + 1) ‖f‖ *
        (1 + |Real.log R|) ^ 2 ≤ T →
      8064 * ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 →
      ∀ x : Ici (0 : ℝ), 5 * (k : ℝ) ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size ((reflectedDiskJet hα J hB (filledDoublingA d) θ0 0).jet le_rfl hα1.le) x φ ≤
          Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := nativeCorrection_centre_schauder hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  intro d δ R L hd0 hd t θ0 hcentre hR hR1 hδ hδ1 ht f T K J hB hT hTK hP hS hK k hk x hx φ
  have hb := halfCorrectionJet_first_bounds hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 ht f
    (filledDoublingA d + 1)
  have hP0 := holeGlobalNativeStripLogRateConstant_nonneg α δ L d t.val (filledDoublingA d + 1) ‖f‖
  set P := holeGlobalNativeStripLogRateConstant α δ L d t.val (filledDoublingA d + 1) ‖f‖ with hPdef
  have h0 : P * R * (1 + |Real.log R|) ^ 2 ≤ T := by
    refine le_trans ?_ hP
    have h1 : 0 ≤ P * (1 + |Real.log R|) ^ 2 := by positivity
    nlinarith
  refine h hd0.le hd hδ.le hδ1.le _ _
    (halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).2.1
    (filledDoublingA d) θ0 le_rfl le_rfl hT hTK
    ((mul_le_mul_of_nonneg_left (norm_halfCorrectionJet_le hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 ht f)
      (by norm_num)).trans hK)
    (fun p hp => (hb p hp).1.trans h0) (fun p hp => (hb p hp).2.1.trans hP)
    (fun p hp => (hb p hp).2.2.trans hP)
    (fun x _ => (halfCorrectionJet_strip_source hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f le_rfl _ _).trans hS)
    k hk x (by linarith) φ


end Steklov.Realization.Analytic
