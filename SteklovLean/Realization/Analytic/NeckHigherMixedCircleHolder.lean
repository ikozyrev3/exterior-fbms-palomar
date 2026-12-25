module

public import SteklovLean.Realization.Analytic.NeckC2NormalTrace
public import SteklovLean.Realization.Analytic.NeckGlobalMixedCircleHolder
public import SteklovLean.Realization.Analytic.NeckHigherClosedMixedBoundary
public import SteklovLean.Realization.Analytic.NeckHigherClosedRadialHessian

@[expose] public section

/-! Original mixed Hessian: uniform angular Holder slices and an actual continuous closed-cylinder representative.
No radial Holder estimate is asserted here. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_00b8a889_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def higherMixedCircleHolderConstant (α : ℝ≥0) : ℝ :=
  (max (globalPoissonDefectBound α) (globalPoissonMixedAngularHolderConstant α)+
    4*poissonJointHolderConstant α*conjugateHolderNormConstant α*
      (max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1))*
    (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))

def higherMixedCircleHolderSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : Icc (-S) S) :
    Source (AddCircle (2*Real.pi)) α :=
  globalPoissonMixedCircleHolderSource hα0 hα1 (higherInteriorGlobalFlatSource hS hα0 hα1.le q) s.val-
    neckCircleRestrictionCLM S α s (higherConjugateBoundarySuperpositionSource hS hα0 hα1 q)

theorem norm_higherMixedCircleHolderSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : Icc (-S) S) :
    ‖higherMixedCircleHolderSource hS hα0 hα1 q s‖ ≤ higherMixedCircleHolderConstant α*‖q‖ := by
  have hK : 0 ≤ max (globalPoissonDefectBound α) (globalPoissonMixedAngularHolderConstant α) :=
    (globalPoissonDefectBound_nonneg α).trans (le_max_left _ _)
  have h0 := (norm_globalPoissonMixedCircleHolderSource_le hα0 hα1
    (higherInteriorGlobalFlatSource hS hα0 hα1.le q) s.val).trans
      (mul_le_mul_of_nonneg_left (norm_higherInteriorGlobalFlatSource_le hS hα0 hα1.le q) hK)
  have h1 := (norm_neckCircleRestrictionCLM_apply_le S α s
    (higherConjugateBoundarySuperpositionSource hS hα0 hα1 q)).trans
      (norm_higherConjugateBoundarySuperpositionSource_le hS hα0 hα1 q)
  unfold higherMixedCircleHolderSource
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ max (globalPoissonDefectBound α) (globalPoissonMixedAngularHolderConstant α)*
        ((14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))*‖q‖)+
      ((4*poissonJointHolderConstant α*conjugateHolderNormConstant α)*
        ((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
          (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))))*‖q‖ := add_le_add h0 h1
    _ = _ := by unfold higherMixedCircleHolderConstant; ring

theorem higherMixedCircleHolderSource_value_interior {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : Icc (-S) S)
    (hs : s.val ∈ Ioo (-S) S) (θ : AddCircle (2*Real.pi)) :
    values (higherMixedCircleHolderSource hS hα0 hα1 q s) θ =
      globalFlatInteriorMixedContribution S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) s.val θ := by
  change globalPoissonMixedDefectBochner (higherInteriorGlobalFlatSource hS hα0 hα1.le q) s.val θ-
    values (higherConjugateBoundarySuperpositionSource hS hα0 hα1 q) (s,θ) = _
  rw [higherConjugateBoundarySuperpositionSource_value_interior hS hα0 hα1 q (s,θ) hs]
  rfl

theorem continuous_higherMixedCircleHolderSource_values {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    Continuous (fun p : AngularCylinder S => values (higherMixedCircleHolderSource hS hα0 hα1 q p.1) p.2) := by
  have he : (fun p : AngularCylinder S => values (higherMixedCircleHolderSource hS hα0 hα1 q p.1) p.2) =
      fun p => globalPoissonMixedDefectIntegral (higherInteriorGlobalFlatSource hS hα0 hα1.le q) p.1.val p.2-
        values (higherConjugateBoundarySuperpositionSource hS hα0 hα1 q) p := by
    funext p
    change globalPoissonMixedDefectBochner (higherInteriorGlobalFlatSource hS hα0 hα1.le q) p.1.val p.2- _ = _
    rw [globalPoissonMixedDefectBochner_value hα0]
    rfl
  rw [he]
  have h0 := (continuous_globalPoissonMixedDefectIntegral hα0 (higherInteriorGlobalFlatSource hS hα0 hα1.le q)).comp
    (neckGlobalInclusionMap S).continuous
  exact h0.sub (values (higherConjugateBoundarySuperpositionSource hS hα0 hα1 q)).continuous

def higherMixedContinuousCylinderField {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : C(AngularCylinder S,ℝ) :=
  ⟨fun p => values (higherMixedCircleHolderSource hS hα0 hα1 q p.1) p.2,
    continuous_higherMixedCircleHolderSource_values hS hα0 hα1 q⟩


theorem higherMixedContinuousCylinderField_angular_holder {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    (s : Icc (-S) S) (θ φ : AddCircle (2*Real.pi)) :
    |higherMixedContinuousCylinderField hS hα0 hα1 q (s,θ)-higherMixedContinuousCylinderField hS hα0 hα1 q (s,φ)| ≤
      (higherMixedCircleHolderConstant α*‖q‖)*(dist θ φ)^(α : ℝ) :=
  (values_holder_bound (higherMixedCircleHolderSource hS hα0 hα1 q s) θ φ).trans
    (mul_le_mul_of_nonneg_right (norm_higherMixedCircleHolderSource_le hS hα0 hα1 q s) (by positivity))


end Steklov.Realization.Analytic.Neck
