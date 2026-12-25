module

public import SteklovLean.Realization.Analytic.NeckFirstErrorLinearity

@[expose] public section

/-! # Bounded linear first-mode outgoing error on complete circle jets -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

theorem firstAngularErrorWeight_nonneg {S : ℝ} (hS : firstDNThreshold ≤ S) : 0 ≤ firstAngularErrorWeight S := by
  have hr := firstGrowingRatio_one_nonneg
  have hS1 := firstDNThreshold_one_le.trans hS
  unfold firstAngularErrorWeight
  positivity

def firstDirichletErrorLinear (χ : ForceProfileCutoff) (S : ℝ) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (right : Bool) : (CircleC2Jet α × CircleC2Jet α) →ₗ[ℝ] CircleC1Jet α where
  toFun p := firstDirichletErrorJetMap χ S hα p.1 p.2 right
  map_add' p q := firstDirichletErrorJetMap_add χ S hα p.1 p.2 q.1 q.2 right
  map_smul' c p := firstDirichletErrorJetMap_smul χ S c hα p.1 p.2 right

theorem firstDirichletErrorLinear_norm_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (right : Bool)
    (p : CircleC2Jet α × CircleC2Jet α) :
    ‖firstDirichletErrorLinear χ S α hα right p‖ ≤ (8 * Real.pi * firstAngularErrorWeight S) * ‖p‖ := by
  calc
    _ ≤ 4 * Real.pi * firstAngularErrorWeight S * (‖p.1‖ + ‖p.2‖) :=
      firstDirichletErrorJetMap_norm_bound χ hS hα p.1 p.2 right
    _ ≤ 4 * Real.pi * firstAngularErrorWeight S * (2 * ‖p‖) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (firstAngularErrorWeight_nonneg hS))
      linarith [norm_fst_le p, norm_snd_le p]
    _ = _ := by ring

def firstDirichletErrorCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (right : Bool) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] CircleC1Jet α :=
  (firstDirichletErrorLinear χ S α hα right).mkContinuous (8 * Real.pi * firstAngularErrorWeight S)
    (firstDirichletErrorLinear_norm_bound χ hS α hα right)

@[simp] theorem firstDirichletErrorCLM_apply (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (right : Bool) (p : CircleC2Jet α × CircleC2Jet α) :
    firstDirichletErrorCLM χ hS α hα right p = firstDirichletErrorJetMap χ S hα p.1 p.2 right := rfl

theorem norm_firstDirichletErrorCLM_le (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (right : Bool) :
    ‖firstDirichletErrorCLM χ hS α hα right‖ ≤ 8 * Real.pi * firstAngularErrorWeight S := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (firstAngularErrorWeight_nonneg hS))
  exact firstDirichletErrorLinear_norm_bound χ hS α hα right

end Steklov.Realization.Analytic.Neck
