module

public import SteklovLean.Realization.Analytic.NeckDirichletErrorOperator
public import SteklovLean.Realization.Analytic.NeckFirstErrorOperator

@[expose] public section

/-! # The combined bounded linear nonconstant boundary correction
Actual first/higher trace errors are added on the same complete jet carriers.
Identification with the derivative of a combined height is a separate adapter.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

def nonconstantDirichletErrorConstant : ℝ :=
  8 * Real.pi * (84 + 32 * firstGrowingRatio 1) + 2 * dirichletHigherUniformConstant

theorem nonconstantDirichletErrorConstant_pos : 0 < nonconstantDirichletErrorConstant := by
  have hr := firstGrowingRatio_one_nonneg
  have hc := dirichletHigherUniformConstant_pos
  unfold nonconstantDirichletErrorConstant
  positivity

def nonconstantDirichletErrorCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (right : Bool) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] CircleC1Jet α :=
  firstDirichletErrorCLM χ hS α hα right +
    higherDirichletErrorCLM (firstDNThreshold_one_le.trans hS) α hα right

@[simp] theorem nonconstantDirichletErrorCLM_apply (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (right : Bool)
    (p : CircleC2Jet α × CircleC2Jet α) :
    nonconstantDirichletErrorCLM χ hS α hα right p =
      firstDirichletErrorJetMap χ S hα p.1 p.2 right +
      higherDirichletErrorJetMap (firstDNThreshold_one_le.trans hS) α hα right p.1 p.2 := rfl

theorem norm_nonconstantDirichletErrorCLM_le (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (right : Bool) :
    ‖nonconstantDirichletErrorCLM χ hS α hα right‖ ≤
      nonconstantDirichletErrorConstant * (1 + S) * Real.exp (-2 * S) := by
  have hS1 := firstDNThreshold_one_le.trans hS
  have hh : 2 * dirichletHigherUniformConstant * Real.exp (-2 * S) ≤
      2 * dirichletHigherUniformConstant * (1 + S) * Real.exp (-2 * S) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + S by linarith)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) dirichletHigherUniformConstant_pos.le)
    simpa only [mul_one] using h
  calc
    _ ≤ ‖firstDirichletErrorCLM χ hS α hα right‖ +
        ‖higherDirichletErrorCLM (firstDNThreshold_one_le.trans hS) α hα right‖ := norm_add_le _ _
    _ ≤ 8 * Real.pi * firstAngularErrorWeight S + 2 * dirichletHigherUniformConstant * Real.exp (-2 * S) :=
      add_le_add (norm_firstDirichletErrorCLM_le χ hS α hα right)
        (norm_higherDirichletErrorCLM_le (firstDNThreshold_one_le.trans hS) α hα right)
    _ ≤ 8 * Real.pi * firstAngularErrorWeight S + 2 * dirichletHigherUniformConstant * (1 + S) * Real.exp (-2 * S) :=
      add_le_add (le_refl _) hh
    _ = _ := by unfold firstAngularErrorWeight nonconstantDirichletErrorConstant; ring


end Steklov.Realization.Analytic.Neck
