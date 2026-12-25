module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatRobinUniform
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedCorrectionHessians

@[expose] public section

/-! Original-source weighted correction bounds uniform on c<=4/5,
covering the stacking c=4/5 and the subcritical doubling range. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem exp_boundary_weight_le_three {a c δ : ℝ} (ha : 0≤a) (hδ1 : δ≤1)
    (hw : zeroField a=c) (hc1 : c≤4/5) : Real.exp (δ*a)≤3 := by
  have htan : Real.tanh a≤4/5 := by simpa only [zeroField] using hw.le.trans hc1
  rw [Real.tanh_eq] at htan
  have hden : 0<Real.exp a+Real.exp (-a) := by positivity
  have hc := (div_le_iff₀ hden).mp htan
  have he : Real.exp a*Real.exp (-a)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hsq := mul_le_mul_of_nonneg_right hc (Real.exp_pos a).le
  have hEa : Real.exp a≤3 := by nlinarith [Real.exp_pos a]
  exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left ha hδ1)).trans hEa

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c) (hc1 : c≤4/5)
    (f : FilledCylinderSource a α)
include hw hc1

theorem norm_filledCylinderWeightedCorrectionBoundaryJet_uniform :
    ‖Real.exp (δ*a) • filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f‖≤
      (3*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (exp_boundary_weight_le_three ha hδ1 hw hc1)
    (norm_filledCylinderFlatCorrectionBoundaryJet_uniform hα hα1 hc hd ha hδ hδ1 hw f)
    (norm_nonneg _) (by norm_num : (0 : ℝ)≤3)).trans_eq (by ring)

theorem norm_filledCylinderWeightedCorrectionAngularHessianSource_uniform :
    ‖filledCylinderWeightedCorrectionAngularHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤
      (3*(weightedPoissonJointConstant α)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  apply (norm_filledCylinderWeightedCorrectionAngularHessianSource_le hα hα1 hc hd ha hδ hδ1 f).trans
  have hC : 0≤weightedPoissonJointConstant α := by positivity [weightedPoissonJointConstant_nonneg α]
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderWeightedCorrectionBoundaryJet_uniform hα hα1 hc hd ha hδ hδ1 hw hc1 f) hC).trans_eq (by ring)

theorem norm_filledCylinderWeightedCorrectionRadialHessianSource_uniform :
    ‖filledCylinderWeightedCorrectionRadialHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤
      (3*(weightedPoissonJointConstant α)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  apply (norm_filledCylinderWeightedCorrectionRadialHessianSource_le hα hα1 hc hd ha hδ hδ1 f).trans
  have hC : 0≤weightedPoissonJointConstant α := by positivity [weightedPoissonJointConstant_nonneg α]
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderWeightedCorrectionBoundaryJet_uniform hα hα1 hc hd ha hδ hδ1 hw hc1 f) hC).trans_eq (by ring)

theorem norm_filledCylinderWeightedCorrectionMixedHessianSource_uniform :
    ‖filledCylinderWeightedCorrectionMixedHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤
      (3*(weightedPoissonJointConstant α*conjugateHolderNormConstant α)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  apply (norm_filledCylinderWeightedCorrectionMixedHessianSource_le hα hα1 hc hd ha hδ hδ1 f).trans
  have hC : 0≤weightedPoissonJointConstant α*conjugateHolderNormConstant α := by positivity [weightedPoissonJointConstant_nonneg α,conjugateHolderNormConstant_nonneg hα]
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderWeightedCorrectionBoundaryJet_uniform hα hα1 hc hd ha hδ hδ1 hw hc1 f) hC).trans_eq (by ring)

end
end Steklov.Realization.Analytic
