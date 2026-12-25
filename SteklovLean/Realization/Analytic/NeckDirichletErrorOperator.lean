module

public import SteklovLean.Realization.Analytic.NeckDirichletErrorSeriesLinearity

@[expose] public section

/-! # A bounded linear higher boundary error on complete compatible carriers
This operator is the proved boundary correction series. Identification with
the DtN map of an infinite interior homogeneous solution remains open.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def higherDirichletErrorLinear {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (right : Bool) : (CircleC2Jet α × CircleC2Jet α) →ₗ[ℝ] CircleC1Jet α where
  toFun p := higherDirichletErrorJetMap hS α hα right p.1 p.2
  map_add' p q := higherDirichletErrorJetMap_add hS α hα p.1 p.2 q.1 q.2 right
  map_smul' c p := higherDirichletErrorJetMap_smul hS α hα p.1 p.2 c right

theorem higherDirichletErrorLinear_norm_bound {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (right : Bool) (p : CircleC2Jet α × CircleC2Jet α) :
    ‖higherDirichletErrorLinear hS α hα right p‖ ≤
      (2 * dirichletHigherUniformConstant * Real.exp (-2 * S)) * ‖p‖ := by
  calc
    _ ≤ dirichletHigherUniformConstant * Real.exp (-2 * S) * (‖p.1‖ + ‖p.2‖) :=
      higherDirichletErrorJetMap_norm_bound hS α hα right p.1 p.2
    _ ≤ dirichletHigherUniformConstant * Real.exp (-2 * S) * (2 * ‖p‖) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg dirichletHigherUniformConstant_pos.le (Real.exp_pos _).le)
      linarith [norm_fst_le p, norm_snd_le p]
    _ = _ := by ring

def higherDirichletErrorCLM {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (right : Bool) : (CircleC2Jet α × CircleC2Jet α) →L[ℝ] CircleC1Jet α :=
  (higherDirichletErrorLinear hS α hα right).mkContinuous
    (2 * dirichletHigherUniformConstant * Real.exp (-2 * S))
    (higherDirichletErrorLinear_norm_bound hS α hα right)

@[simp] theorem higherDirichletErrorCLM_apply {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (right : Bool) (p : CircleC2Jet α × CircleC2Jet α) :
    higherDirichletErrorCLM hS α hα right p = higherDirichletErrorJetMap hS α hα right p.1 p.2 := rfl

theorem norm_higherDirichletErrorCLM_le {S : ℝ} (hS : 1 ≤ S) (α : ℝ≥0) (hα : (α : ℝ) ≤ 1)
    (right : Bool) :
    ‖higherDirichletErrorCLM hS α hα right‖ ≤ 2 * dirichletHigherUniformConstant * Real.exp (-2 * S) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (by norm_num) dirichletHigherUniformConstant_pos.le) (Real.exp_pos _).le)
  exact higherDirichletErrorLinear_norm_bound hS α hα right


end Steklov.Realization.Analytic.Neck
