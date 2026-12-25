module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedCorrectionUniform
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedFlatHessianSources

@[expose] public section

/-! Actual weighted Hessians of the original higher Green field, with
uniform bounds on the stacking and subcritical doubling parameter range. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_917af5e5_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderWeightedHigherRadialConstant (α : ℝ≥0) (δ : ℝ) : ℝ :=
  (weightedRadialPoissonHolderConstant α δ)*(14+8*filledCylinderHigherHolderConstant α)+
    3*(weightedPoissonJointConstant α)*filledCylinderFlatCorrectionUniformConstant α

def filledCylinderWeightedHigherAngularConstant (α : ℝ≥0) (δ : ℝ) : ℝ :=
  (1+weightedRadialPoissonHolderConstant α δ)*(14+8*filledCylinderHigherHolderConstant α)+
    3*(weightedPoissonJointConstant α)*filledCylinderFlatCorrectionUniformConstant α

def filledCylinderWeightedHigherMixedConstant (α : ℝ≥0) (δ : ℝ) : ℝ :=
  (weightedMixedPoissonHolderConstant α δ)*(14+8*filledCylinderHigherHolderConstant α)+
    3*(weightedPoissonJointConstant α*conjugateHolderNormConstant α)*filledCylinderFlatCorrectionUniformConstant α

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

def filledCylinderWeightedHigherRadialHessianSource : FilledCylinderSource a α :=
  filledCylinderWeightedFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1 f+
    filledCylinderWeightedCorrectionRadialHessianSource hα hα1 hc hd ha hδ hδ1.le f

theorem filledCylinderWeightedHigherRadialHessianSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*values (filledCylinderHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1.le f) p := by
  change values (filledCylinderWeightedFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p+
    values (filledCylinderWeightedCorrectionRadialHessianSource hα hα1 hc hd ha hδ hδ1.le f) p=_
  rw [filledCylinderWeightedFlatRadialHessianSource_values,filledCylinderWeightedCorrectionRadialHessianSource_values]
  change _=Real.exp (δ*p.1.val)*(values (filledCylinderFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1.le f) (p.1.val,p.2)+_)
  rw [filledCylinderFlatRadialHessianSource_values]
  ring
  all_goals rfl

theorem norm_filledCylinderWeightedHigherRadialHessianSource_uniform (hw : zeroField a=c) (hc1 : c≤4/5) :
    ‖filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤filledCylinderWeightedHigherRadialConstant α δ*‖f‖ := by
  apply (norm_add_le _ _).trans
  exact (add_le_add (norm_filledCylinderWeightedFlatRadialHessianSource_le hα hα1 hc hd ha hδ hδ1 f)
    (norm_filledCylinderWeightedCorrectionRadialHessianSource_uniform hα hα1 hc hd ha hδ hδ1.le hw hc1 f)).trans_eq
      (by unfold filledCylinderWeightedHigherRadialConstant; ring)

def filledCylinderWeightedHigherAngularHessianSource : FilledCylinderSource a α :=
  filledCylinderWeightedFlatAngularHessianSource hα hα1 hc hd ha hδ hδ1 f+
    filledCylinderWeightedCorrectionAngularHessianSource hα hα1 hc hd ha hδ hδ1.le f

theorem filledCylinderWeightedHigherAngularHessianSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*values (filledCylinderHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1.le f) p := by
  change values (filledCylinderWeightedFlatAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p+
    values (filledCylinderWeightedCorrectionAngularHessianSource hα hα1 hc hd ha hδ hδ1.le f) p=_
  rw [filledCylinderWeightedFlatAngularHessianSource_values,filledCylinderWeightedCorrectionAngularHessianSource_values]
  change _=Real.exp (δ*p.1.val)*((values (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) (p.1.val,p.2)-
    values (filledCylinderFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1.le f) (p.1.val,p.2))+_)
  rw [filledCylinderFlatRadialHessianSource_values]
  change Real.exp (δ*p.1.val)*(_-_)+_=_
  simp only [wholeCylinderFlatAngularHessian,ContinuousMap.sub_apply,globalSourceAngularSlice,ContinuousMap.coe_mk,values]
  ring
  all_goals rfl

theorem norm_filledCylinderWeightedHigherAngularHessianSource_uniform (hw : zeroField a=c) (hc1 : c≤4/5) :
    ‖filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤filledCylinderWeightedHigherAngularConstant α δ*‖f‖ := by
  apply (norm_add_le _ _).trans
  exact (add_le_add (norm_filledCylinderWeightedFlatAngularHessianSource_le hα hα1 hc hd ha hδ hδ1 f)
    (norm_filledCylinderWeightedCorrectionAngularHessianSource_uniform hα hα1 hc hd ha hδ hδ1.le hw hc1 f)).trans_eq
      (by unfold filledCylinderWeightedHigherAngularConstant; ring)

def filledCylinderWeightedHigherMixedHessianSource : FilledCylinderSource a α :=
  filledCylinderWeightedFlatMixedHessianSource hα hα1 hc hd ha hδ hδ1 f+
    filledCylinderWeightedCorrectionMixedHessianSource hα hα1 hc hd ha hδ hδ1.le f

theorem filledCylinderWeightedHigherMixedHessianSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*values (filledCylinderHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1.le f) p := by
  change values (filledCylinderWeightedFlatMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p+
    values (filledCylinderWeightedCorrectionMixedHessianSource hα hα1 hc hd ha hδ hδ1.le f) p=_
  rw [filledCylinderWeightedFlatMixedHessianSource_values,filledCylinderWeightedCorrectionMixedHessianSource_values]
  change _=Real.exp (δ*p.1.val)*(values (wholeCylinderFlatMixedSource hα hα1
    (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f)) (p.1.val,p.2)+_)
  rw [wholeCylinderFlatMixedSource_values]
  ring
  all_goals rfl

theorem norm_filledCylinderWeightedHigherMixedHessianSource_uniform (hw : zeroField a=c) (hc1 : c≤4/5) :
    ‖filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤filledCylinderWeightedHigherMixedConstant α δ*‖f‖ := by
  apply (norm_add_le _ _).trans
  exact (add_le_add (norm_filledCylinderWeightedFlatMixedHessianSource_le hα hα1 hc hd ha hδ hδ1 f)
    (norm_filledCylinderWeightedCorrectionMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1.le hw hc1 f)).trans_eq
      (by unfold filledCylinderWeightedHigherMixedConstant; ring)


end
end Steklov.Realization.Analytic
