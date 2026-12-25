module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveHigherFiniteNorm
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedHigherFiniteC2Jet
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedHigherC2Norm

@[expose] public section

/-! Explicit original-source complete higher C2 estimate without lower or
upper restrictions on c. Dependence on the boundary location is retained. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

def filledCylinderPositiveHigherC2Constant (a : ℝ) (α : ℝ≥0) (δ : ℝ) : ℝ :=
  33*filledCylinderHigherHolderConstant α+
    13*((weightedRadialPoissonHolderConstant α δ)*(14+8*filledCylinderHigherHolderConstant α)+
      Real.exp (δ*a)*weightedPoissonJointConstant α*filledCylinderFlatCorrectionUniformConstant α)+
    9*((1+weightedRadialPoissonHolderConstant α δ)*(14+8*filledCylinderHigherHolderConstant α)+
      Real.exp (δ*a)*weightedPoissonJointConstant α*filledCylinderFlatCorrectionUniformConstant α)+
    6*((weightedMixedPoissonHolderConstant α δ)*(14+8*filledCylinderHigherHolderConstant α)+
      Real.exp (δ*a)*(weightedPoissonJointConstant α*conjugateHolderNormConstant α)*filledCylinderFlatCorrectionUniformConstant α)

theorem norm_filledCylinderWeightedHigherFiniteC2Jet_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α) :
    ‖filledCylinderWeightedHigherFiniteC2Jet_positive hα hα1 hc hcritical ha hδ hδ1 hw f‖≤
      filledCylinderPositiveHigherC2Constant a α δ*‖f‖ := by
  have h := norm_weightedC2Coordinates_le hδ hδ1.le
    (filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f)
    (filledCylinderWeightedHigherRadialFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f)
    (filledCylinderWeightedHigherAngularFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f)
    (filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
    (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
    (filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
  change ‖filledCylinderWeightedHigherFiniteCoordinates_positive hα hα1 hc hcritical ha hδ hδ1 hw f‖≤_
  have hV := norm_filledCylinderHigherWeightedSource_le_positive hα hα1.le hc hcritical hδ hδ1.le f
  have hR := norm_filledCylinderWeightedHigherRadialFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f
  have hA := norm_filledCylinderWeightedHigherAngularFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f
  have hRR := norm_filledCylinderWeightedHigherRadialHessianSource_finite_positive hα hα1 hc hcritical ha hδ hδ1 f hw
  have hRA := norm_filledCylinderWeightedHigherMixedHessianSource_finite_positive hα hα1 hc hcritical ha hδ hδ1 f hw
  have hAA := norm_filledCylinderWeightedHigherAngularHessianSource_finite_positive hα hα1 hc hcritical ha hδ hδ1 f hw
  unfold filledCylinderWeightedHigherFiniteCoordinates_positive filledCylinderPositiveHigherC2Constant
  nlinarith only [h,hV,hR,hA,hRR,hRA,hAA]

end Steklov.Realization.Analytic
