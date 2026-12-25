module

public import SteklovLean.Realization.Analytic.NeckGlobalMixedAngularHolder
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedBochner

@[expose] public section

/-! Actual angular Holder carrier of every whole-line mixed bulk slice, uniformly in radius. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_2637965c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonMixedCircleHolderSource {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) : Source (AddCircle (2*Real.pi)) α :=
  ofBounded (BoundedContinuousFunction.mkOfCompact (globalPoissonMixedDefectBochner q s))
    (globalPoissonMixedAngularHolderConstant α*‖q‖) (fun θ φ => by
      change |globalPoissonMixedDefectBochner q s θ-globalPoissonMixedDefectBochner q s φ| ≤ _
      rw [globalPoissonMixedDefectBochner_value hα0,globalPoissonMixedDefectBochner_value hα0]
      exact abs_globalPoissonMixedDefectIntegral_angle_sub_holder_le hα0 hα1 q s θ φ)


theorem norm_globalPoissonMixedCircleHolderSource_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) :
    ‖globalPoissonMixedCircleHolderSource hα0 hα1 q s‖ ≤
      max (globalPoissonDefectBound α) (globalPoissonMixedAngularHolderConstant α)*‖q‖ := by
  have hA := globalPoissonMixedAngularHolderConstant_nonneg hα0 hα1
  have hC : ‖BoundedContinuousFunction.mkOfCompact (globalPoissonMixedDefectBochner q s)‖ ≤ globalPoissonDefectBound α*‖q‖ :=
    norm_globalPoissonMixedDefectBochner_le hα0 q s
  calc
    _ ≤ max ‖BoundedContinuousFunction.mkOfCompact (globalPoissonMixedDefectBochner q s)‖
        (globalPoissonMixedAngularHolderConstant α*‖q‖) := norm_ofBounded_le _ (mul_nonneg hA (norm_nonneg q)) _
    _ ≤ max (globalPoissonDefectBound α*‖q‖) (globalPoissonMixedAngularHolderConstant α*‖q‖) := max_le_max hC le_rfl
    _ = _ := (max_mul_of_nonneg _ _ (norm_nonneg q)).symm

end Steklov.Realization.Analytic.Neck
