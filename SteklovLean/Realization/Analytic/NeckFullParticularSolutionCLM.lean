module

public import SteklovLean.Realization.Analytic.NeckHalfParticularSolutionCLM
public import SteklovLean.Realization.Analytic.NeckSurfaceParticularExistence

@[expose] public section

/-! Package the full reference-neck particular solution and its two actual
first-mode source coefficients as a bounded linear map. Both the angular
Holder source and two prescribed waist gauges remain explicit inputs. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

/-- Insert an actual full-cylinder source and the two first-mode waist gauges
into the product carrier of the constructive full-neck inverse. -/
def fullNeckParticularDataCLM {S : ℝ} (α : ℝ≥0) :
    (AngularSource S α × (ℝ × ℝ)) →L[ℝ] NeckSourceGaugeData S α :=
  (ContinuousLinearMap.id ℝ _).prod
    (0 : (AngularSource S α × (ℝ × ℝ)) →L[ℝ] ℝ × ℝ)

@[simp] theorem fullNeckParticularDataCLM_apply {S : ℝ} (α : ℝ≥0)
    (x : AngularSource S α × (ℝ × ℝ)) :
    fullNeckParticularDataCLM α x = fullSurfaceParticularData x.1 x.2 := rfl

@[simp] theorem norm_fullNeckParticularDataCLM_apply {S : ℝ} (α : ℝ≥0)
    (x : AngularSource S α × (ℝ × ℝ)) :
    ‖fullNeckParticularDataCLM α x‖ = ‖x‖ := by
  change max ‖x‖ ‖(0 : ℝ × ℝ)‖ = ‖x‖
  simp

/-- The complete full-neck compatible C²,α height as a bounded linear
operator on source and two-gauge data. -/
def fullNeckParticularJetCLM (χ : ForceProfileCutoff) {S : ℝ}
    (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    (AngularSource S α × (ℝ × ℝ)) →L[ℝ]
      NeckC2HolderJet (show 0 ≤ S by linarith) α :=
  (gaugedFullSourceCompatibleCLM χ hS hα0 hα1).comp
    (fullNeckParticularDataCLM α)

@[simp] theorem fullNeckParticularJetCLM_apply
    (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : AngularSource S α × (ℝ × ℝ)) :
    fullNeckParticularJetCLM χ hS hα0 hα1 x =
      gaugedFullSourceCompatibleCLM χ hS hα0 hα1
        (fullSurfaceParticularData x.1 x.2) := rfl

/-- The two actual full-neck first-source coefficients as a bounded linear
map on the source carrier. -/
def fullNeckParticularCoefficientsCLM (χ : ForceProfileCutoff) {S : ℝ}
    (hS : 1 ≤ S) (α : ℝ≥0) : AngularSource S α →L[ℝ] ℝ × ℝ :=
  (jointFirstSourceCoefficientCLM χ (show 0 < S by linarith) α false).prod
    (jointFirstSourceCoefficientCLM χ (show 0 < S by linarith) α true)

@[simp] theorem fullNeckParticularCoefficientsCLM_apply
    (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (q : AngularSource S α) :
    fullNeckParticularCoefficientsCLM χ hS α q =
      (jointFirstSourceCoefficient χ (show 0 < S by linarith) q false,
        jointFirstSourceCoefficient χ (show 0 < S by linarith) q true) := by
  rfl

/-- The source-correction pair depends continuously and linearly on the
forcing, and is independent of the prescribed waist gauges. -/
def fullNeckParticularCorrectionCLM (χ : ForceProfileCutoff) {S : ℝ}
    (hS : 1 ≤ S) (α : ℝ≥0) :
    (AngularSource S α × (ℝ × ℝ)) →L[ℝ] ℝ × ℝ :=
  (fullNeckParticularCoefficientsCLM χ hS α).comp
    (ContinuousLinearMap.fst ℝ _ _)

@[simp] theorem fullNeckParticularCorrectionCLM_apply
    (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (x : AngularSource S α × (ℝ × ℝ)) :
    fullNeckParticularCorrectionCLM χ hS α x =
      (jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 false,
        jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 true) := by
  rfl

/-- The article-shaped full-neck particular solution pair `(height, z)` is a
bounded linear map of the actual source and prescribed gauge vector. -/
def fullNeckParticularSolutionCLM (χ : ForceProfileCutoff) {S : ℝ}
    (hS : 1 ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    (AngularSource S α × (ℝ × ℝ)) →L[ℝ]
      (NeckC2HolderJet (show 0 ≤ S by linarith) α × (ℝ × ℝ)) :=
  (fullNeckParticularJetCLM χ hS hα0 hα1).prod
    (fullNeckParticularCorrectionCLM χ hS α)

@[simp] theorem fullNeckParticularSolutionCLM_apply
    (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : AngularSource S α × (ℝ × ℝ)) :
    fullNeckParticularSolutionCLM χ hS hα0 hα1 x =
      (gaugedFullSourceCompatibleCLM χ hS hα0 hα1
          (fullSurfaceParticularData x.1 x.2),
        (jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 false,
          jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 true)) := by
  change (fullNeckParticularJetCLM χ hS hα0 hα1 x,
    fullNeckParticularCorrectionCLM χ hS α x) = _
  rw [fullNeckParticularJetCLM_apply,
    fullNeckParticularCorrectionCLM_apply]

theorem norm_fullNeckParticularJetCLM_apply_le
    (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : AngularSource S α × (ℝ × ℝ)) :
    ‖fullNeckParticularJetCLM χ hS hα0 hα1 x‖ ≤
      gaugedFullSourceUniformConstant χ α * (1 + S) ^ 2 * ‖x‖ := by
  rw [fullNeckParticularJetCLM_apply, ← fullNeckParticularDataCLM_apply]
  have h := norm_gaugedFullSourceCompatibleCLM_uniform_le χ hS hα0 hα1
    (fullNeckParticularDataCLM α x)
  rw [norm_fullNeckParticularDataCLM_apply] at h
  exact h

theorem norm_fullNeckParticularCorrectionCLM_apply_le
    (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (x : AngularSource S α × (ℝ × ℝ)) :
    ‖fullNeckParticularCorrectionCLM χ hS α x‖ ≤
      16 * Real.pi * ‖x‖ := by
  rw [fullNeckParticularCorrectionCLM_apply]
  simp only [Prod.norm_def, Real.norm_eq_abs]
  have hpair := jointFirstSourceCoefficient_pair_bound χ
    (show 0 < S by linarith) (x.1, (0 : ℝ × ℝ))
  have hpair' :
      |jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 false| +
        |jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 true| ≤
      16 * Real.pi * ‖x.1‖ := by
    simpa [Prod.norm_def] using hpair
  have hfalse :
      |jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 false| ≤
        16 * Real.pi * ‖x.1‖ := by
    have hnonneg := abs_nonneg
      (jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 true)
    linarith
  have htrue :
      |jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 true| ≤
        16 * Real.pi * ‖x.1‖ := by
    have hnonneg := abs_nonneg
      (jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 false)
    linarith
  have hsource : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have hfalse' :
      |jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 false| ≤
        16 * Real.pi * ‖x‖ :=
    hfalse.trans (mul_le_mul_of_nonneg_left hsource (by positivity))
  have htrue' :
      |jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1 true| ≤
        16 * Real.pi * ‖x‖ :=
    htrue.trans (mul_le_mul_of_nonneg_left hsource (by positivity))
  exact max_le hfalse' htrue'


/-- The same full-neck operator solves the actual source equation. -/
theorem fullNeckParticularSolutionCLM_equation
    (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : AngularSource S α × (ℝ × ℝ)) (t : Icc (-S) S)
    (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice
        (fullNeckParticularSolutionCLM χ hS hα0 hα1 x).1 t θ -
      fullCoreSource χ t.val * realCirclePair (2 * Real.pi) 1
        (fullNeckParticularSolutionCLM χ hS hα0 hα1 x).2.1
        (fullNeckParticularSolutionCLM χ hS hα0 hα1 x).2.2 θ =
      values x.1 (t, θ) := by
  rw [fullNeckParticularSolutionCLM_apply]
  simpa [fullSurfaceParticularData] using
    gaugedFullSourceCompatibleCLM_coordinate_equation χ hS hα0 hα1
      (fullSurfaceParticularData x.1 x.2) t θ

/-- Both prescribed first-mode waist gauges are retained by the full-neck
operator output. -/
theorem fullNeckParticularSolutionCLM_first_gauge
    (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (x : AngularSource S α × (ℝ × ℝ)) (sine : Bool) :
    2 * continuousAngularMomentCLM sine 1
      (neckSourceAngularSliceCLM α ⟨0, by linarith, by linarith⟩
        ((fullNeckParticularSolutionCLM χ hS hα0 hα1 x).1).val.1) =
      if sine then x.2.2 else x.2.1 := by
  simpa only [fullNeckParticularSolutionCLM_apply,
    fullNeckParticularJetCLM_apply, fullNeckParticularDataCLM_apply] using
    fullSurfaceParticular_first_gauge χ hS hα0 hα1 x.1 x.2 sine


end Steklov.Realization.Analytic.Neck

open Steklov.Realization.Analytic.Neck


