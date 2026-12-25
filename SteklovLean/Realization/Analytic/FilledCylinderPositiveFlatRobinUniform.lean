module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatRobinUniform
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrectionBoundary

@[expose] public section

/-! Actual positive-c closed-end Hessians of the original higher field,
constructed from the exact flat and Poisson decomposition. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_07f165a0_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_filledCylinderFlatRobinData_uniform_positive
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α) :
    ‖filledCylinderFlatRobinData_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      filledCylinderFlatRobinDataUniformConstant α*‖f‖ := by
  have hcabs : |c|≤1 := by rw [← hw]; exact abs_zeroField_le a
  apply (norm_wholeCylinderFlatRobinData_uniform_le hα hα1 _ _ hcabs a).trans
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderHigherFlatGlobalSource_le_positive hα hα1.le hc hcritical ha hδ hδ1 f)
    (wholeCylinderFlatRobinUniformConstant_nonneg α)).trans_eq
    (by unfold filledCylinderFlatRobinDataUniformConstant; ring)

theorem norm_filledCylinderFlatCorrectionBoundaryJet_uniform_positive
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α) :
    ‖filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      filledCylinderFlatCorrectionUniformConstant α*‖f‖ := by
  have hcabs : |c|≤1 := by rw [← hw]; exact abs_zeroField_le a
  apply (norm_filledCylinderFlatCorrectionBoundaryJet_le_positive hα hα1 hc hcritical ha hδ hδ1 f).trans
  have h0 := mul_le_mul_of_nonneg_right (circleRobinC2Constant_le_one α hcabs)
    (norm_nonneg (filledCylinderFlatRobinData_positive hα hα1 hc hcritical ha hδ hδ1 f))
  apply h0.trans
  exact (mul_le_mul_of_nonneg_left
    (norm_filledCylinderFlatRobinData_uniform_positive hα hα1 hc hcritical ha hδ hδ1 hw f)
    (circleRobinC2Constant_nonneg α 1)).trans_eq
    (by unfold filledCylinderFlatCorrectionUniformConstant; ring)


end Steklov.Realization.Analytic
