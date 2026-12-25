module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatRobinUniform
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedCorrectionHessians

@[expose] public section

/-! Original-source bounds for all positive c; the explicit boundary weight
retains the parameter dependence required away from compact c ranges. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α)
include hw

theorem norm_filledCylinderWeightedCorrectionBoundaryJet_finite_positive :
    ‖Real.exp (δ*a) • filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      (Real.exp (δ*a)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderFlatCorrectionBoundaryJet_uniform_positive hα hα1 hc hcritical ha hδ hδ1 hw f)
    (Real.exp_pos _).le).trans_eq (by ring)

theorem norm_filledCylinderWeightedCorrectionAngularHessianSource_finite_positive :
    ‖filledCylinderWeightedCorrectionAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      (Real.exp (δ*a)*(weightedPoissonJointConstant α)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  apply (norm_filledCylinderWeightedCorrectionAngularHessianSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f).trans
  have hC : 0≤(weightedPoissonJointConstant α) := by positivity [weightedPoissonJointConstant_nonneg α,conjugateHolderNormConstant_nonneg hα]
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderWeightedCorrectionBoundaryJet_finite_positive hα hα1 hc hcritical ha hδ hδ1 hw f) hC).trans_eq (by ring)

theorem norm_filledCylinderWeightedCorrectionRadialHessianSource_finite_positive :
    ‖filledCylinderWeightedCorrectionRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      (Real.exp (δ*a)*(weightedPoissonJointConstant α)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  apply (norm_filledCylinderWeightedCorrectionRadialHessianSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f).trans
  have hC : 0≤(weightedPoissonJointConstant α) := by positivity [weightedPoissonJointConstant_nonneg α,conjugateHolderNormConstant_nonneg hα]
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderWeightedCorrectionBoundaryJet_finite_positive hα hα1 hc hcritical ha hδ hδ1 hw f) hC).trans_eq (by ring)

theorem norm_filledCylinderWeightedCorrectionMixedHessianSource_finite_positive :
    ‖filledCylinderWeightedCorrectionMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      (Real.exp (δ*a)*(weightedPoissonJointConstant α*conjugateHolderNormConstant α)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  apply (norm_filledCylinderWeightedCorrectionMixedHessianSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f).trans
  have hC : 0≤(weightedPoissonJointConstant α*conjugateHolderNormConstant α) := by positivity [weightedPoissonJointConstant_nonneg α,conjugateHolderNormConstant_nonneg hα]
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderWeightedCorrectionBoundaryJet_finite_positive hα hα1 hc hcritical ha hδ hδ1 hw f) hC).trans_eq (by ring)

end
end Steklov.Realization.Analytic
