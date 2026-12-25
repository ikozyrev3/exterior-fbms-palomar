module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatCorrectionBoundary
public import SteklovLean.Realization.Analytic.Holder.CircleRobinUniformNorms
public import SteklovLean.Realization.Analytic.WholeCylinderFlatUniformNorms

@[expose] public section

/-! Uniform estimates for the actual Robin forcing and correction Hessian
sources in the original filled-cylinder source norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def filledCylinderFlatRobinDataUniformConstant (α : ℝ≥0) : ℝ :=
  wholeCylinderFlatRobinUniformConstant α*(56+32*filledCylinderHigherHolderConstant α)

def filledCylinderFlatCorrectionUniformConstant (α : ℝ≥0) : ℝ :=
  circleRobinC2Constant α 1*filledCylinderFlatRobinDataUniformConstant α

theorem norm_filledCylinderFlatRobinData_uniform
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α) :
    ‖filledCylinderFlatRobinData hα hα1 hc hd ha hδ hδ1 f‖≤
      filledCylinderFlatRobinDataUniformConstant α*‖f‖ := by
  have hcabs : |c|≤1 := by rw [← hw]; exact abs_zeroField_le a
  apply (norm_wholeCylinderFlatRobinData_uniform_le hα hα1 _ _ hcabs a).trans
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderHigherFlatGlobalSource_le hα hα1.le hc hd ha hδ hδ1 f)
    (wholeCylinderFlatRobinUniformConstant_nonneg α)).trans_eq
    (by unfold filledCylinderFlatRobinDataUniformConstant; ring)

theorem norm_filledCylinderFlatCorrectionBoundaryJet_uniform
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α) :
    ‖filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f‖≤
      filledCylinderFlatCorrectionUniformConstant α*‖f‖ := by
  have hcabs : |c|≤1 := by rw [← hw]; exact abs_zeroField_le a
  apply (norm_filledCylinderFlatCorrectionBoundaryJet_le hα hα1 hc hd ha hδ hδ1 f).trans
  have h0 := mul_le_mul_of_nonneg_right (circleRobinC2Constant_le_one α hcabs)
    (norm_nonneg (filledCylinderFlatRobinData hα hα1 hc hd ha hδ hδ1 f))
  apply h0.trans
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderFlatRobinData_uniform hα hα1 hc hd ha hδ hδ1 hw f)
    (circleRobinC2Constant_nonneg α 1)).trans_eq
    (by unfold filledCylinderFlatCorrectionUniformConstant; ring)


end Steklov.Realization.Analytic
