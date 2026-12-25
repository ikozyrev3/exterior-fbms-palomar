module

public import SteklovLean.Realization.Analytic.ArticleHalfCentreSourcePatchRate
public import SteklovLean.Realization.Analytic.FilledNativeCircleNormalIdentity
public import SteklovLean.Realization.Analytic.FilledNativePhysicalPatchBound
public import SteklovLean.Realization.Analytic.FullLiftHeightNorm
public import SteklovLean.Realization.Analytic.HoleNativeTraceSmallness

@[expose] public section

/-! For lem:lift, doubling, one full cut as the source: the traces of the canonical lift at its own cut. The value is
`f + O*(R)‖f‖` in `C^{2,α}` of the whole circle and the normal derivative is `|∂_φ| f + O*(R)‖f‖` in `C^{1,α}`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_be0e4319_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Circles of radius at most one around a full centre lie in the interior of the sheet. -/
theorem full_circle_interior {d S : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d)) (hS : 0 ≤ S) (hS1 : S ≤ 1)
    (θ : AddCircle (2 * Real.pi)) :
    filledDoublingA d < (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) θ S).1 := by
  have hk := filledDoublingScale_pos hd0 hd t.property
  change filledDoublingA d < t.val + S * 1 * circleCosine (2 * Real.pi) 1 θ / filledDoublingScale d t.val
  have hcos : -1 ≤ circleCosine (2 * Real.pi) 1 θ := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact (Real.neg_one_le_cos x).trans_eq (circleFirstCosine_real x).symm
  have h1 : -(1 / filledDoublingScale d t.val) ≤
      S * 1 * circleCosine (2 * Real.pi) 1 θ / filledDoublingScale d t.val := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hk.le
  have h2 : 4 / filledDoublingScale d t.val ≤ t.val - filledDoublingA d := (div_le_iff₀ hk).mpr (by linarith)
  have h3 : 1 / filledDoublingScale d t.val < 4 / filledDoublingScale d t.val :=
    div_lt_div_of_pos_right (by norm_num) hk
  linarith

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d))
  (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The correction from a full centre on the unit disk around it, in the `C^{2,α}` norm at scale `R`. -/
theorem fullCorrection_physical_patch_bound (ht : t.val ≤ filledDoublingT d + L) (f : CircleMeanZeroC2Jet α)
    (Z : Set (filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0)))
    (hZ : ∀ z ∈ Z, ‖z.val‖ ≤ 1) :
    filledPhysicalScaledPatchC2Norm d (filledDoublingScale_pos hd0.le hd t.property) (t.val, θ0) R Z
      (fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) ≤
      holeNativeCorrectionPatchBound α δ L d t.val R ‖f‖ := by
  let q := fullBoundaryCompactResidualCLM hd0 hd t θ0 hfull hR hR1 hα hα1 f
  let G := filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0 q
  have hq := fullBoundaryResidualCLM_spec hd0.le hd t θ0 hfull hR hR1 hα hα1 f
  have hc := fullBoundaryCorrectionCLM_spec hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
  have hG : ∀ p, values G p = Real.exp (δ * p.1.val) * filledNativeToCylinderFactor d p.1.val *
      filledPhysicalPeriodizedForcing t θ0 q.val p :=
    filledPeriodizedForcingCLM_values hd0.le hd hα1.le t θ0 q
  have hb := filledPeriodizedCorrection_native_physical_patch_bound hd0 hd hδ hδ1 hα hα1 t θ0 q.val
    (fullBoundaryCompactResidual_integrable hd0 hd t θ0 hfull hR hR1 hα hα1 f) hR
    (holeResidualSharpCompactConstant_nonneg hα) (norm_nonneg f) hq.2.2.2.2.2.2.1 q.property hq.2.2.1
    (fullBoundaryCompactResidual_mass_le hd0 hd t θ0 hfull hR hR1 hα hα1 f) G hG
    (fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f).2 (fun p _ => hc.1 p) hc.2.1 ht hR1
    hq.2.2.2.2.2.1 hc.2.2.2 Z hZ
  let A := holeResidualCorrectionValueBound α d t.val R ‖f‖
  let J := (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41) * holeResidualSharpCompactConstant α * R * ‖f‖
  have hJ : 0 ≤ J := by
    dsimp only [J]
    positivity [filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L, holeResidualSharpCompactConstant_nonneg hα]
  have he := hb.trans_eq (show _ = 512 * (25 * max A 0 + 65 * (8 * filledOmegaC2JetBound) * J) by
    dsimp only [A, J]
    unfold holeResidualCorrectionValueBound
    ring)
  exact (he.trans (native_patch_scalar_domination A hJ)).trans_eq (by
    dsimp only [A, J]
    unfold holeNativeCorrectionPatchBound holeCorrectionPatchBound
    ring)

/-- **The traces of the full-centre lift at its own cut**, `‖z‖ = R`: the errors of the value and of the normal
derivative are compatible jets on the whole circle with a common bound. -/
theorem fullBoundaryLiftValue_own_traces (ht : t.val ≤ filledDoublingT d + L) (f : CircleMeanZeroC2Jet α) :
    ∃ (V : CircleC2Jet α) (W : CircleC1Jet α), ‖V‖ + ‖W‖ ≤ holeNativeTraceErrorBound α δ L d t.val R ‖f‖ ∧
      ∀ θ : AddCircle (2 * Real.pi),
        fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
          (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) θ R) = f.val.val.1 θ + V.val.1 θ ∧
        -R * derivWithin (fun r => fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
          (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) θ r)) (Ici R) R =
          values (poissonNormalHolderCLM hα hα1 f.val).val.1 θ + values W.val.1 θ := by
  have hk := filledDoublingScale_pos hd0.le hd t.property
  let k := filledDoublingScale d t.val
  have hinterior := full_circle_interior hd0.le hd t θ0 hfull hR.le hR1
  have hcircle : ∀ θ, holePolarPoint R 1 θ ∈ filledDoublingComplexEndDomain d k (t.val, θ0) := by
    intro θ
    exact (hinterior θ).le
  let Z : Set (filledDoublingComplexEndDomain d k (t.val, θ0)) := {z | ‖z.val‖ ≤ 1}
  have hCZ : ∀ θ, (⟨holePolarPoint R 1 θ, hcircle θ⟩ : filledDoublingComplexEndDomain d k (t.val, θ0)) ∈ Z := by
    intro θ
    change ‖holePolarPoint R 1 θ‖ ≤ 1
    rw [holePolarPoint_norm hR.le zero_le_one θ, mul_one]; exact hR1
  let z := fullBoundaryCorrectionCLM hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
  let J := fullCorrectionJet hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
  refine ⟨-filledPhysicalCircleValueJet hk hR.le (t.val, θ0) hα1.le Z hcircle hCZ J hinterior,
    filledPhysicalCircleNormalJet hk hR.le (t.val, θ0) hα1.le Z hcircle hCZ J hinterior, ?_, fun θ => ⟨?_, ?_⟩⟩
  · rw [norm_neg]
    exact (filledPhysicalCircleTrace_pair_norm_le d hk hR.le (t.val, θ0) hα1.le Z hcircle hCZ J hinterior).trans
      (mul_le_mul_of_nonneg_left
        (fullCorrection_physical_patch_bound hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 ht f Z fun z hz => hz) (by norm_num))
  · have h := filledHomogeneousLift_value_error_is_compatible_trace hd0.le hd hα hα1 hδ.le hδ1.le
      t θ0 z.1 z.2 f.val hR hR1 Z hcircle hCZ hinterior θ
    have h1 := filledHomogeneousQuotient_real hd0.le hd hα1.le hδ.le hδ1.le t
      ⟨(filledPhysicalRadialCurve k (t.val, θ0) θ R).1, (hinterior θ).le⟩ θ0 R
      (filledPhysicalRadialCurve k (t.val, θ0) θ R).2 f.val z.1 z.2
    exact sub_eq_iff_eq_add'.mp ((congrArg (fun x => x - f.val.val.1 θ) h1).symm.trans h)
  · have h := filledHomogeneousLift_normal_error_is_compatible_trace hd0.le hd hα hα1 hδ.le hδ1.le
      t θ0 z.1 z.2 f.val hR hR1 Z hcircle hCZ hinterior θ
    exact sub_eq_iff_eq_add'.mp h

end

/-- The trace error bound is `O*(R)`: at most `B R (1 + |log R|)^43 N` when `1/d ≤ C (1 + |log R|)`. -/
theorem holeNativeTraceErrorBound_rate {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ L C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d t R N : ℝ}, FilledPole d → d ≤ 1 / 2 → filledDoublingA d ≤ t → t ≤ filledDoublingT d + L →
      0 < R → R ≤ 1 → 1 / |d| ≤ C * (1 + |Real.log R|) → 0 ≤ N →
      holeNativeTraceErrorBound α δ L d t R N ≤ B * R * (1 + |Real.log R|) ^ 43 * N := by
  set K := |holeNativeSourcePatchArticleRateConstant α δ L C| with hK
  refine ⟨320 * K * 2 ^ 43, by positivity, ?_⟩
  intro d t R N hd0 hd hta ht hR hR1 hdY hN
  have hτ : 0 < (2 / 5 * R) ^ 2 := by positivity
  have hRτ : R = realizationArticleCutRadius ((2 / 5 * R) ^ 2) := by
    unfold realizationArticleCutRadius
    rw [Real.sqrt_sq (by positivity)]; ring
  have hlogR : Real.log R ≤ 0 := Real.log_nonpos hR.le hR1
  have hc : Real.log ((2 / 5 * R) ^ 2) = 2 * (Real.log R - Real.log (5 / 2)) := by
    rw [Real.log_pow, Real.log_mul (by norm_num) hR.ne', show (2 : ℝ) / 5 = (5 / 2)⁻¹ by norm_num, Real.log_inv]
    push_cast; ring
  have hlo : 1 / 2 ≤ Real.log (5 / 2) := by
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 5 / 2 by norm_num)
    linarith [Real.log_two_gt_d9]
  have hhi : Real.log (5 / 2) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have habs : |Real.log ((2 / 5 * R) ^ 2)| = 2 * (|Real.log R| + Real.log (5 / 2)) := by
    rw [hc, abs_of_nonpos hlogR, abs_of_nonpos (by linarith)]; ring
  have hge : 1 + |Real.log R| ≤ |Real.log ((2 / 5 * R) ^ 2)| := by
    rw [habs]; linarith [abs_nonneg (Real.log R)]
  have hle : |Real.log ((2 / 5 * R) ^ 2)| ≤ 2 * (1 + |Real.log R|) := by rw [habs]; linarith
  have h := holeNativeCorrectionPatchBound_le_article_log_power hα hδ hδ1 hd0 hd hta ht hτ hRτ hC
    (by rw [← one_div]; exact hdY.trans (mul_le_mul_of_nonneg_left hge hC))
    (by linarith [abs_nonneg (Real.log R)]) hN
  unfold holeNativeTraceErrorBound
  have h1 : holeNativeSourcePatchArticleRateConstant α δ L C * N * R ≤ K * N * R := by
    gcongr
    exact le_abs_self _
  calc 320 * holeNativeCorrectionPatchBound α δ L d t R N
      ≤ 320 * (holeNativeSourcePatchArticleRateConstant α δ L C * N * R * |Real.log ((2 / 5 * R) ^ 2)| ^ 43) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 320 * (K * N * R * (2 * (1 + |Real.log R|)) ^ 43) := by gcongr
    _ = _ := by rw [mul_pow]; ring


end Steklov.Realization.Analytic
