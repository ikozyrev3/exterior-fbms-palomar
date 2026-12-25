module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonAngularHolder
public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricDefectRadialHolder

@[expose] public section

/-! Actual joint same-exponent Holder source reconstructed from the full Poisson radial defect. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_f8bddd16_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonJointHolderConstant (α : ℝ≥0) : ℝ :=
  globalPoissonRadialHolderConstant α+globalPoissonAngularHolderConstant α

theorem abs_globalPoissonRadialDefectBochner_joint_sub_holder_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α)
    (p z : GlobalAngularCylinder) :
    |globalPoissonRadialDefectBochner q p.1 p.2-globalPoissonRadialDefectBochner q z.1 z.2| ≤
      globalPoissonJointHolderConstant α*‖q‖*(dist p z)^(α : ℝ) := by
  have hR : |globalPoissonRadialDefectBochner q p.1 p.2-globalPoissonRadialDefectBochner q z.1 p.2| ≤
      globalPoissonRadialHolderConstant α*‖q‖*|p.1-z.1|^(α : ℝ) :=
    (ContinuousMap.norm_coe_le_norm (globalPoissonRadialDefectBochner q p.1-globalPoissonRadialDefectBochner q z.1) p.2).trans
      (norm_globalPoissonRadialDefectBochner_sub_holder_le hα0 hα1 q p.1 z.1)
  have hA := abs_globalPoissonRadialDefectBochner_angle_sub_holder_le hα0 hα1 q z.1 p.2 z.2
  have hdR : |p.1-z.1| ≤ dist p z := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hdA : dist p.2 z.2 ≤ dist p z := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hRp := Real.rpow_le_rpow (abs_nonneg (p.1-z.1)) hdR α.property
  have hAp := Real.rpow_le_rpow dist_nonneg hdA α.property
  have hR' := hR.trans (mul_le_mul_of_nonneg_left hRp (mul_nonneg
    (globalPoissonRadialHolderConstant_nonneg hα0 hα1) (norm_nonneg q)))
  have hA' := hA.trans (mul_le_mul_of_nonneg_left hAp (mul_nonneg
    (globalPoissonAngularHolderConstant_nonneg hα0 hα1) (norm_nonneg q)))
  have he : globalPoissonRadialDefectBochner q p.1 p.2-globalPoissonRadialDefectBochner q z.1 z.2 =
      (globalPoissonRadialDefectBochner q p.1 p.2-globalPoissonRadialDefectBochner q z.1 p.2)+
      (globalPoissonRadialDefectBochner q z.1 p.2-globalPoissonRadialDefectBochner q z.1 z.2) := by ring
  rw [he]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ globalPoissonRadialHolderConstant α*‖q‖*(dist p z)^(α : ℝ)+
        globalPoissonAngularHolderConstant α*‖q‖*(dist p z)^(α : ℝ) := add_le_add hR' hA'
    _ = _ := by unfold globalPoissonJointHolderConstant; ring

def globalPoissonRadialDefectBounded {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) : GlobalAngularCylinder →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => globalPoissonRadialDefectBochner q p.1 p.2)
    (by
      have he : (fun p : GlobalAngularCylinder => globalPoissonRadialDefectBochner q p.1 p.2) =
          fun p => globalPoissonRadialDefectIntegral q p.1 p.2 :=
        funext fun p => globalPoissonRadialDefectBochner_value hα0 q p.1 p.2
      rw [he]
      exact continuous_globalPoissonRadialDefectIntegral hα0 q)
    (globalPoissonDefectBound α*‖q‖)
    (fun p => (ContinuousMap.norm_coe_le_norm _ p.2).trans (norm_globalPoissonRadialDefectBochner_le hα0 q p.1))

def globalPoissonRadialDefectSource {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) : Source GlobalAngularCylinder α :=
  ofBounded (globalPoissonRadialDefectBounded hα0 q) (globalPoissonJointHolderConstant α*‖q‖)
    (abs_globalPoissonRadialDefectBochner_joint_sub_holder_le hα0 hα1 q)

theorem values_globalPoissonRadialDefectSource {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (p : GlobalAngularCylinder) :
    values (globalPoissonRadialDefectSource hα0 hα1 q) p = globalPoissonRadialDefectBochner q p.1 p.2 := rfl

theorem norm_globalPoissonRadialDefectSource_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) :
    ‖globalPoissonRadialDefectSource hα0 hα1 q‖ ≤
      max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*‖q‖ := by
  have hJ : 0 ≤ globalPoissonJointHolderConstant α :=
    add_nonneg (globalPoissonRadialHolderConstant_nonneg hα0 hα1) (globalPoissonAngularHolderConstant_nonneg hα0 hα1)
  have hC : ‖globalPoissonRadialDefectBounded hα0 q‖ ≤ globalPoissonDefectBound α*‖q‖ :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (mul_nonneg (globalPoissonDefectBound_nonneg α) (norm_nonneg q)) _
  calc
    _ ≤ max ‖globalPoissonRadialDefectBounded hα0 q‖ (globalPoissonJointHolderConstant α*‖q‖) :=
      norm_ofBounded_le _ (mul_nonneg hJ (norm_nonneg q)) _
    _ ≤ max (globalPoissonDefectBound α*‖q‖) (globalPoissonJointHolderConstant α*‖q‖) := max_le_max hC le_rfl
    _ = _ := (max_mul_of_nonneg _ _ (norm_nonneg q)).symm

end Steklov.Realization.Analytic.Neck
