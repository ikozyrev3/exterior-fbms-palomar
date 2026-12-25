module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonPropagation
public import SteklovLean.Realization.Analytic.NeckHigherBoundaryPoissonDensities
public import SteklovLean.Realization.Analytic.NeckPoissonHalfCylinderMaps

@[expose] public section

/-! Actual closed Holder superposition of conjugate boundary densities. Mixed-series identification is separate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_0c2725a1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckConjugateBoundarySuperpositionCLM (S : ℝ) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    CircleHolderMeanZeroPair α →L[ℝ] AngularSource S α :=
  ((nonexpandingSourcePullbackCLM α (neckLeftPoissonMap S) (neckLeftPoissonMap_isometry S).lipschitzWith).comp
    ((halfCylinderConjugateHolderCLM hα0 hα1).comp ((circleHolderMeanZeroSubmodule α).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))))-
  ((nonexpandingSourcePullbackCLM α (neckRightPoissonMap S) (neckRightPoissonMap_isometry S).lipschitzWith).comp
    ((halfCylinderConjugateHolderCLM hα0 hα1).comp ((circleHolderMeanZeroSubmodule α).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))))

theorem neckConjugateBoundarySuperpositionCLM_values (S : ℝ) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (d : CircleHolderMeanZeroPair α) (p : AngularCylinder S) :
    values (neckConjugateBoundarySuperpositionCLM S hα0 hα1 d) p =
      halfCylinderConjugate hα0 d.1.val (neckLeftPoissonMap S p)-
        halfCylinderConjugate hα0 d.2.val (neckRightPoissonMap S p) := by
  change values (halfCylinderConjugateHolderCLM hα0 hα1 d.1.val) (neckLeftPoissonMap S p)-
    values (halfCylinderConjugateHolderCLM hα0 hα1 d.2.val) (neckRightPoissonMap S p) = _
  rw [halfCylinderConjugateHolderCLM_values,halfCylinderConjugateHolderCLM_values]

theorem norm_neckConjugateBoundarySuperpositionCLM_apply_le (S : ℝ) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (d : CircleHolderMeanZeroPair α) :
    ‖neckConjugateBoundarySuperpositionCLM S hα0 hα1 d‖ ≤ (2*poissonJointHolderConstant α*conjugateHolderNormConstant α)*‖d‖ := by
  have hC := mul_nonneg (poissonJointHolderConstant_nonneg α) (conjugateHolderNormConstant_nonneg hα0)
  have hL := (norm_nonexpandingSourcePullback_le (neckLeftPoissonMap S) (neckLeftPoissonMap_isometry S).lipschitzWith
    (halfCylinderConjugateHolderCLM hα0 hα1 d.1.val)).trans (norm_halfCylinderConjugateHolderCLM_apply_le hα0 hα1 d.1.val)
  have hR := (norm_nonexpandingSourcePullback_le (neckRightPoissonMap S) (neckRightPoissonMap_isometry S).lipschitzWith
    (halfCylinderConjugateHolderCLM hα0 hα1 d.2.val)).trans (norm_halfCylinderConjugateHolderCLM_apply_le hα0 hα1 d.2.val)
  have hL' := hL.trans (mul_le_mul_of_nonneg_left (norm_fst_le d) hC)
  have hR' := hR.trans (mul_le_mul_of_nonneg_left (norm_snd_le d) hC)
  change ‖nonexpandingSourcePullback (neckLeftPoissonMap S) (neckLeftPoissonMap_isometry S).lipschitzWith
      (halfCylinderConjugateHolderCLM hα0 hα1 d.1.val)-
    nonexpandingSourcePullback (neckRightPoissonMap S) (neckRightPoissonMap_isometry S).lipschitzWith
      (halfCylinderConjugateHolderCLM hα0 hα1 d.2.val)‖ ≤ _
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (poissonJointHolderConstant α*conjugateHolderNormConstant α)*‖d‖+
        (poissonJointHolderConstant α*conjugateHolderNormConstant α)*‖d‖ := add_le_add hL' hR'
    _ = _ := by ring

def higherConjugateBoundarySuperpositionSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : AngularSource S α :=
  neckConjugateBoundarySuperpositionCLM S hα0 hα1 (higherHessianBoundaryDensityPair hS hα0 hα1 q)

theorem norm_higherConjugateBoundarySuperpositionSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherConjugateBoundarySuperpositionSource hS hα0 hα1 q‖ ≤
      ((4*poissonJointHolderConstant α*conjugateHolderNormConstant α)*
        ((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
          (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))))*‖q‖ := by
  have hC : 0 ≤ 2*poissonJointHolderConstant α*conjugateHolderNormConstant α := by
    positivity [poissonJointHolderConstant_nonneg α,conjugateHolderNormConstant_nonneg hα0]
  calc
    _ ≤ (2*poissonJointHolderConstant α*conjugateHolderNormConstant α)*‖higherHessianBoundaryDensityPair hS hα0 hα1 q‖ :=
      norm_neckConjugateBoundarySuperpositionCLM_apply_le S hα0 hα1 _
    _ ≤ (2*poissonJointHolderConstant α*conjugateHolderNormConstant α)*
        ((2*((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
          (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))))*‖q‖) :=
      mul_le_mul_of_nonneg_left (norm_higherHessianBoundaryDensityPair_le hS hα0 hα1 q) hC
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
