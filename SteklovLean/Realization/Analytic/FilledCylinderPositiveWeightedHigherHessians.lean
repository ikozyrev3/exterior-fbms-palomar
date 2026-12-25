module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveHessianSources
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedCorrectionBounds
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedFlatHessianSources

@[expose] public section

/-! Actual weighted Hessians of the original higher Green field for c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_1aa619f4_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

def filledCylinderWeightedHigherRadialHessianSource_positive : FilledCylinderSource a α :=
  filledCylinderWeightedFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f+
    filledCylinderWeightedCorrectionRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f

theorem filledCylinderWeightedHigherRadialHessianSource_values_positive (p : FilledCylinder a) :
    values (filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*values (filledCylinderHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) p := by
  change values (filledCylinderWeightedFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p+
    values (filledCylinderWeightedCorrectionRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) p=_
  rw [filledCylinderWeightedFlatRadialHessianSource_values_positive,filledCylinderWeightedCorrectionRadialHessianSource_values_positive]
  change _=Real.exp (δ*p.1.val)*(values (filledCylinderFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) (p.1.val,p.2)+_)
  rw [filledCylinderFlatRadialHessianSource_values_positive]
  ring
  all_goals rfl

def filledCylinderWeightedHigherAngularHessianSource_positive : FilledCylinderSource a α :=
  filledCylinderWeightedFlatAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f+
    filledCylinderWeightedCorrectionAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f

theorem filledCylinderWeightedHigherAngularHessianSource_values_positive (p : FilledCylinder a) :
    values (filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*values (filledCylinderHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) p := by
  change values (filledCylinderWeightedFlatAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p+
    values (filledCylinderWeightedCorrectionAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) p=_
  rw [filledCylinderWeightedFlatAngularHessianSource_values_positive,filledCylinderWeightedCorrectionAngularHessianSource_values_positive]
  change _=Real.exp (δ*p.1.val)*((values (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (p.1.val,p.2)-
    values (filledCylinderFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) (p.1.val,p.2))+_)
  rw [filledCylinderFlatRadialHessianSource_values_positive]
  change Real.exp (δ*p.1.val)*(_-_)+_=_
  simp only [wholeCylinderFlatAngularHessian,ContinuousMap.sub_apply,globalSourceAngularSlice,ContinuousMap.coe_mk,values]
  ring
  all_goals rfl

def filledCylinderWeightedHigherMixedHessianSource_positive : FilledCylinderSource a α :=
  filledCylinderWeightedFlatMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f+
    filledCylinderWeightedCorrectionMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f

theorem filledCylinderWeightedHigherMixedHessianSource_values_positive (p : FilledCylinder a) :
    values (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*values (filledCylinderHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) p := by
  change values (filledCylinderWeightedFlatMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p+
    values (filledCylinderWeightedCorrectionMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) p=_
  rw [filledCylinderWeightedFlatMixedHessianSource_values_positive,filledCylinderWeightedCorrectionMixedHessianSource_values_positive]
  change _=Real.exp (δ*p.1.val)*(values (wholeCylinderFlatMixedSource hα hα1
    (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (p.1.val,p.2)+_)
  rw [wholeCylinderFlatMixedSource_values]
  ring
  all_goals rfl


theorem norm_filledCylinderWeightedHigherRadialHessianSource_finite_positive (hw : zeroField a=c) :
    ‖filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      ((weightedRadialPoissonHolderConstant α δ)*(14+8*filledCylinderHigherHolderConstant α)+
        Real.exp (δ*a)*(weightedPoissonJointConstant α)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  apply (norm_add_le _ _).trans
  exact (add_le_add (norm_filledCylinderWeightedFlatRadialHessianSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f)
    (norm_filledCylinderWeightedCorrectionRadialHessianSource_finite_positive hα hα1 hc hcritical ha hδ hδ1.le hw f)).trans_eq (by ring)

theorem norm_filledCylinderWeightedHigherAngularHessianSource_finite_positive (hw : zeroField a=c) :
    ‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      ((1+weightedRadialPoissonHolderConstant α δ)*(14+8*filledCylinderHigherHolderConstant α)+
        Real.exp (δ*a)*(weightedPoissonJointConstant α)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  apply (norm_add_le _ _).trans
  exact (add_le_add (norm_filledCylinderWeightedFlatAngularHessianSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f)
    (norm_filledCylinderWeightedCorrectionAngularHessianSource_finite_positive hα hα1 hc hcritical ha hδ hδ1.le hw f)).trans_eq (by ring)

theorem norm_filledCylinderWeightedHigherMixedHessianSource_finite_positive (hw : zeroField a=c) :
    ‖filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      ((weightedMixedPoissonHolderConstant α δ)*(14+8*filledCylinderHigherHolderConstant α)+
        Real.exp (δ*a)*(weightedPoissonJointConstant α*conjugateHolderNormConstant α)*filledCylinderFlatCorrectionUniformConstant α)*‖f‖ := by
  apply (norm_add_le _ _).trans
  exact (add_le_add (norm_filledCylinderWeightedFlatMixedHessianSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f)
    (norm_filledCylinderWeightedCorrectionMixedHessianSource_finite_positive hα hα1 hc hcritical ha hδ hδ1.le hw f)).trans_eq (by ring)

end
end Steklov.Realization.Analytic
