module

public import SteklovLean.Realization.Analytic.Holder.NonexpandingSourcePullback
public import SteklovLean.Realization.Analytic.NeckBoundaryPoissonCoupling
public import SteklovLean.Realization.Analytic.NeckPoissonHalfCylinderMaps

@[expose] public section

/-! Genuine closed-cylinder Holder Poisson solution with two prescribed mean-zero boundary values. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_94fdf8fc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckPoissonSuperpositionCLM (S : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    CircleHolderMeanZeroPair α →L[ℝ] AngularSource S α :=
  ((nonexpandingSourcePullbackCLM α (neckLeftPoissonMap S) (neckLeftPoissonMap_isometry S).lipschitzWith).comp
    ((halfCylinderPoissonHolderCLM hα1).comp ((circleHolderMeanZeroSubmodule α).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))))+
  ((nonexpandingSourcePullbackCLM α (neckRightPoissonMap S) (neckRightPoissonMap_isometry S).lipschitzWith).comp
    ((halfCylinderPoissonHolderCLM hα1).comp ((circleHolderMeanZeroSubmodule α).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))))

theorem neckPoissonSuperpositionCLM_values (S : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (d : CircleHolderMeanZeroPair α) (p : AngularCylinder S) :
    values (neckPoissonSuperpositionCLM S hα1 d) p =
      halfCylinderPoisson (sourceToContinuousCLM α d.1.val) (neckLeftPoissonMap S p)+
        halfCylinderPoisson (sourceToContinuousCLM α d.2.val) (neckRightPoissonMap S p) := by
  change values (halfCylinderPoissonHolderSource hα1 d.1.val) (neckLeftPoissonMap S p)+
    values (halfCylinderPoissonHolderSource hα1 d.2.val) (neckRightPoissonMap S p) = _
  rw [halfCylinderPoissonHolderSource_values,halfCylinderPoissonHolderSource_values]

theorem norm_neckPoissonSuperpositionCLM_apply_le (S : ℝ) {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (d : CircleHolderMeanZeroPair α) :
    ‖neckPoissonSuperpositionCLM S hα1 d‖ ≤ (2*poissonJointHolderConstant α)*‖d‖ := by
  have hL := (norm_nonexpandingSourcePullback_le (neckLeftPoissonMap S) (neckLeftPoissonMap_isometry S).lipschitzWith
    (halfCylinderPoissonHolderSource hα1 d.1.val)).trans (norm_halfCylinderPoissonHolderSource_le hα1 d.1.val)
  have hR := (norm_nonexpandingSourcePullback_le (neckRightPoissonMap S) (neckRightPoissonMap_isometry S).lipschitzWith
    (halfCylinderPoissonHolderSource hα1 d.2.val)).trans (norm_halfCylinderPoissonHolderSource_le hα1 d.2.val)
  have hL' := hL.trans (mul_le_mul_of_nonneg_left (norm_fst_le d) (poissonJointHolderConstant_nonneg α))
  have hR' := hR.trans (mul_le_mul_of_nonneg_left (norm_snd_le d) (poissonJointHolderConstant_nonneg α))
  change ‖nonexpandingSourcePullback (neckLeftPoissonMap S) (neckLeftPoissonMap_isometry S).lipschitzWith
      (halfCylinderPoissonHolderSource hα1 d.1.val)+
    nonexpandingSourcePullback (neckRightPoissonMap S) (neckRightPoissonMap_isometry S).lipschitzWith
      (halfCylinderPoissonHolderSource hα1 d.2.val)‖ ≤ _
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ poissonJointHolderConstant α*‖d‖+poissonJointHolderConstant α*‖d‖ := add_le_add hL' hR'
    _ = _ := by ring

def neckClosedPoissonDirichletCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) < 1) :
    CircleHolderMeanZeroPair α →L[ℝ] AngularSource S α :=
  (neckPoissonSuperpositionCLM S hα1).comp (neckBoundaryPoissonInverseCLM hS α)

theorem norm_neckClosedPoissonDirichletCLM_apply_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : CircleHolderMeanZeroPair α) :
    ‖neckClosedPoissonDirichletCLM hS hα1 q‖ ≤ (4*poissonJointHolderConstant α)*‖q‖ := by
  calc
    _ ≤ (2*poissonJointHolderConstant α)*‖neckBoundaryPoissonInverseCLM hS α q‖ :=
      norm_neckPoissonSuperpositionCLM_apply_le S hα1 _
    _ ≤ (2*poissonJointHolderConstant α)*(2*‖q‖) :=
      mul_le_mul_of_nonneg_left (norm_neckBoundaryPoissonInverse_apply_le hS α q) (by positivity [poissonJointHolderConstant_nonneg α])
    _ = _ := by ring


end Steklov.Realization.Analytic.Neck
