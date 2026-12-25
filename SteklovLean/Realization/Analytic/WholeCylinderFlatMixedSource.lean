module

public import SteklovLean.Realization.Analytic.WholeCylinderFlatMixedHolder

@[expose] public section

/-! Genuine complete joint Holder carrier of the actual whole-line mixed
Hessian, with an explicit operator norm bound. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_aba5a01c_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def wholeCylinderFlatMixedBounded {α : ℝ≥0} (hα : 0<(α : ℝ))
    (q : Source GlobalAngularCylinder α) : GlobalAngularCylinder →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => globalPoissonMixedDefectBochner q p.1 p.2)
    (by
      have he : (fun p : GlobalAngularCylinder => globalPoissonMixedDefectBochner q p.1 p.2)=
          fun p => globalPoissonMixedDefectIntegral q p.1 p.2 :=
        funext (fun p => globalPoissonMixedDefectBochner_value hα q p.1 p.2)
      rw [he]
      exact continuous_globalPoissonMixedDefectIntegral hα q)
    (globalPoissonDefectBound α*‖q‖)
    (fun p => (ContinuousMap.norm_coe_le_norm _ p.2).trans (norm_globalPoissonMixedDefectBochner_le hα q p.1))

def wholeCylinderFlatMixedSource {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source GlobalAngularCylinder α) : Source GlobalAngularCylinder α :=
  ofBounded (wholeCylinderFlatMixedBounded hα q) (wholeCylinderMixedJointHolderConstant α*‖q‖)
    (abs_wholeCylinderMixed_joint_sub_holder hα hα1 q)

theorem wholeCylinderFlatMixedSource_values {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source GlobalAngularCylinder α) (p : GlobalAngularCylinder) :
    values (wholeCylinderFlatMixedSource hα hα1 q) p=globalPoissonMixedDefectBochner q p.1 p.2 := rfl

theorem norm_wholeCylinderFlatMixedSource_le {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (q : Source GlobalAngularCylinder α) :
    ‖wholeCylinderFlatMixedSource hα hα1 q‖ ≤
      max (globalPoissonDefectBound α) (wholeCylinderMixedJointHolderConstant α)*‖q‖ := by
  have hJ : 0≤wholeCylinderMixedJointHolderConstant α :=
    add_nonneg (wholeCylinderMixedRadialHolderConstant_nonneg hα hα1)
      (globalPoissonMixedAngularHolderConstant_nonneg hα hα1)
  have hB : ‖wholeCylinderFlatMixedBounded hα q‖≤globalPoissonDefectBound α*‖q‖ :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (mul_nonneg (globalPoissonDefectBound_nonneg α) (norm_nonneg q)) _
  calc
    _ ≤ max ‖wholeCylinderFlatMixedBounded hα q‖ (wholeCylinderMixedJointHolderConstant α*‖q‖) :=
      norm_ofBounded_le _ (mul_nonneg hJ (norm_nonneg q)) _
    _ ≤ max (globalPoissonDefectBound α*‖q‖) (wholeCylinderMixedJointHolderConstant α*‖q‖) :=
      max_le_max hB le_rfl
    _ = _ := (max_mul_of_nonneg _ _ (norm_nonneg q)).symm

end Steklov.Realization.Analytic
