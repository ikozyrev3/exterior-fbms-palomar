module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import SteklovLean.Realization.Analytic.FilledCorrectionGlobalNativeStripPatch
public import SteklovLean.Realization.Analytic.FilledCorrectionGlobalPotentialBound
public import SteklovLean.Realization.Analytic.LogPoleRadiusDifference

@[expose] public section

/-! For lem:sheet and (eq:monopole), half centres. The corrections of the logarithmic fields with radii `S ≤ R ≤ 2S`
differ by `O*(R)`: the difference of the sources satisfies the bounds used in lem:lift for data of a fixed norm `N`, so
the value bound on the whole sheet and the scaled `C^{2,α}` bound on strips are the ones of lem:lift. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_0f402e63_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem one_le_holeDyadicCutoffConstant_zero : 1 ≤ holeDyadicCutoffConstant 0 := by
  have h1 : filledRadialCutoffDerivative 0 (1 / 2) = 1 := by
    change filledRadialCutoffProfile (1 / 2) = 1
    apply filledRadialCutoffProfile.one_of_mem_closedBall
    have h : |(1 / 2 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, filledRadialCutoffProfile] using h
  have h2 := abs_filledRadialCutoffDerivative_le 0 (1 / 2)
  rw [h1, abs_one] at h2
  unfold holeDyadicCutoffConstant
  linarith [filledRadialCutoffBound_nonneg 1]

theorem holeResidualSharpCompactConstant_pos {α : ℝ≥0} (hα : 0 < (α : ℝ)) : 0 < holeResidualSharpCompactConstant α := by
  have hK := holeJointCutoffResidualConstant_nonneg α
  have hW : 0 < weightedPoissonJointConstant α := by
    unfold weightedPoissonJointConstant
    have := poissonJointHolderConstant_nonneg α
    positivity
  have hC0 : 0 < holeDyadicCutoffConstant 0 := by linarith [one_le_holeDyadicCutoffConstant_zero]
  have hC1 := holeDyadicCutoffConstant_nonneg 1
  have hP : 0 < firstHolderProjectionConstant α := by unfold firstHolderProjectionConstant; positivity
  have hN : 0 ≤ poissonNormalHolderConstant α := mul_nonneg (conjugateHolderNormConstant_nonneg hα) hP.le
  have hb := filledDoublingGlobalDriftSize_nonneg
  have hp : 0 < filledDoublingGlobalPotentialSize := by
    unfold filledDoublingGlobalPotentialSize
    have h1 := articleOmegaLogProfileBound_nonneg 1
    have h2 := articleOmegaLogProfileBound_nonneg 2
    positivity
  have hc : 0 < holeGlobalCutoffResidualConstant α := by
    unfold holeGlobalCutoffResidualConstant holeJointFullCutoffBoundValue
    positivity
  unfold holeResidualSharpCompactConstant holeGlobalMetricResidualConstant
  positivity

/-- The norm of the data for which the estimates of lem:lift dominate the difference of two logarithmic residuals. -/
def logPoleDifferenceNorm {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) : ℝ :=
  80 * logPoleEnvelope hα1 / holeResidualSharpCompactConstant α

theorem logPoleDifferenceNorm_nonneg {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    0 ≤ logPoleDifferenceNorm hα1 :=
  div_nonneg (mul_nonneg (by norm_num) (logPoleEnvelope_nonneg hα1)) (holeResidualSharpCompactConstant_pos hα).le

theorem sharp_mul_logPoleDifferenceNorm {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    holeResidualSharpCompactConstant α * logPoleDifferenceNorm hα1 = 80 * logPoleEnvelope hα1 :=
  mul_div_cancel₀ _ (holeResidualSharpCompactConstant_pos hα).ne'

section
variable {d δ R S : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hS : 0 < S)
  (hS1 : S ≤ 1)

/-- The correction is linear in the source, so the difference of two corrections is the correction of the difference. -/
theorem logPoleFilledCorrection_sub :
    logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 hR hR1 - logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t θ0 hS hS1 =
      filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0
        (logPoleRadiusDifference hd0.le hd hα1.le t hR hR1 hS hS1) :=
  (map_sub (filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0) _ _).symm

/-- **The corrections with radii `S ≤ R ≤ 2S` differ by `O*(R)`**: on the whole sheet, and in the scaled `C^{2,α}`
norm on patches of radius `R/4`, with the bounds of lem:lift for data of norm `logPoleDifferenceNorm`. -/
theorem logPoleFilledCorrection_radius_bounds (hcentre : t.val = filledDoublingA d) (hSR : S ≤ R) (hRS : R ≤ 2 * S)
    {L : ℝ} (ht : t.val ≤ filledDoublingT d + L) :
    let z := filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0
      (logPoleRadiusDifference hd0.le hd hα1.le t hR hR1 hS hS1)
    (∀ p : FilledCylinder (filledDoublingA d), |filledWeightedEndValue δ z.1 z.2 p| ≤
      holeGlobalCorrectionValueBound α d t.val p.1.val R (logPoleDifferenceNorm hα1.le)) ∧
    ∀ b : ℝ, filledScaledPatchC2Norm (R / 4) {p : FilledCylinder (filledDoublingA d) | p.1.val ≤ b}
      (filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2) ≤
        holeGlobalNativeStripPatchBound α δ L d t.val b R (logPoleDifferenceNorm hα1.le) := by
  intro z
  set q := logPoleRadiusDifference hd0.le hd hα1.le t hR hR1 hS hS1 with hqdef
  let G := filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q
  have hc := filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 q
  have hG : ∀ p, values G p = Real.exp (δ * p.1.val) * filledNativeToCylinderFactor d p.1.val *
      filledPhysicalPeriodizedForcing t θ0 q.val p :=
    filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q
  have hE := logPoleEnvelope_nonneg hα1.le
  have hN := logPoleDifferenceNorm_nonneg hα hα1.le
  have hCN := sharp_mul_logPoleDifferenceNorm hα hα1.le
  have hq : ∀ z, |values q.val z| ≤ (holeResidualSharpCompactConstant α / R) * logPoleDifferenceNorm hα1.le := by
    intro z
    refine (abs_logPoleRadiusDifference_le hd0.le hd hα1.le t hR hR1 hS hS1 hRS z).trans ?_
    rw [div_mul_eq_mul_div, hCN]
    exact div_le_div_of_nonneg_right (by linarith) hR.le
  have hscaled : sourceScaledHolderNorm R q.val ≤
      (holeResidualSharpCompactConstant α / R) * logPoleDifferenceNorm hα1.le :=
    (scaledNorm_logPoleRadiusDifference_le hd0.le hd hα1.le t hR hR1 hS hS1 hSR hRS).trans_eq
      (by rw [div_mul_eq_mul_div, hCN])
  have hmass := logPoleRadiusDifference_mass hd0.le hd hα1.le t hR hR1 hS hS1 hcentre hSR hRS θ0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hG0 := holeGlobalMetricResidualConstant_nonneg hα
  have hmass' := hmass.trans (show 3 * Real.pi * logPoleEnvelope hα1.le * R ≤
      Real.pi * holeResidualSharpCompactConstant α * R * logPoleDifferenceNorm hα1.le +
        (2 + |Real.log R| / Real.log 2) *
          (4 * Real.pi * holeGlobalMetricResidualConstant α * R * logPoleDifferenceNorm hα1.le) by
    have h1 : Real.pi * holeResidualSharpCompactConstant α * R * logPoleDifferenceNorm hα1.le =
        80 * (Real.pi * logPoleEnvelope hα1.le * R) := by
      linear_combination Real.pi * R * hCN
    have h2 : 0 ≤ Real.pi * logPoleEnvelope hα1.le * R := by positivity
    have h3 : 0 ≤ (2 + |Real.log R| / Real.log 2) *
        (4 * Real.pi * holeGlobalMetricResidualConstant α * R * logPoleDifferenceNorm hα1.le) := by positivity
    rw [h1]
    linarith)
  have hglobal : ∀ p : FilledCylinder (filledDoublingA d), |filledWeightedEndValue δ z.1 z.2 p| ≤
      holeGlobalCorrectionValueBound α d t.val p.1.val R (logPoleDifferenceNorm hα1.le) := by
    intro p
    exact filledPeriodizedCorrection_global_value_bound hd0 hd hδ hδ1 hα hα1 t θ0 q.val
      (logPoleRadiusDifference_integrable hd0.le hd hα1.le t hR hR1 hS hS1) hR
      (holeResidualSharpCompactConstant_nonneg hα) hN hq q.property
      (fun w hw hw2 => logPoleRadiusDifference_zero hd0.le hd hα1.le t hR hR1 hS hS1 hcentre hSR θ0 hw
        (by linarith)) hmass' G hG z.2 (fun p _ => hc.1 p) hc.2.1 p
  refine ⟨hglobal, fun b => ?_⟩
  exact filledPeriodizedCorrection_global_native_strip_C2_bound_of_norm hd0 hd hδ hδ1 hα hα1 t θ0 hN hR hR1 ht
    q.val q.property G hG z.2 hc.2.2.2 hscaled hglobal {p | p.1.val ≤ b} (fun p hp => hp) (by positivity) le_rfl

end


end Steklov.Realization.Analytic
