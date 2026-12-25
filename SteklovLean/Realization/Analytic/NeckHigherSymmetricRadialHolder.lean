module

public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricDefectHolderSource
public import SteklovLean.Realization.Analytic.NeckHigherInteriorRealFields

@[expose] public section

/-! Exact same-alpha bulk radial Hessian adapter for the original higher Jacobi solution. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_11eef2db_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_higherInteriorGlobalFlatSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) :
    ‖higherInteriorGlobalFlatSource hS hα0 hα1 q‖ ≤
      (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))*‖q‖ :=
  (norm_neckGlobalSourceExtensionCLM_apply_le (show 0 ≤ S by linarith) α _).trans
    (norm_higherAngularFlatSource_le hS hα0 hα1 q)

def higherSymmetricRadialHolderSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : Source GlobalAngularCylinder α :=
  globalSymmetricPoissonDefectSource hα0 hα1 (higherInteriorGlobalFlatSource hS hα0 hα1.le q)

theorem values_higherSymmetricRadialHolderSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (p : GlobalAngularCylinder) :
    values (higherSymmetricRadialHolderSource hS hα0 hα1 q) p =
      globalSymmetricPoissonDefect (higherInteriorGlobalFlatSource hS hα0 hα1.le q) p.1 p.2 :=
  values_globalSymmetricPoissonDefectSource hα0 hα1 _ p

theorem norm_higherSymmetricRadialHolderSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherSymmetricRadialHolderSource hS hα0 hα1 q‖ ≤
      (max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖ := by
  have hC : 0 ≤ max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α) :=
    (globalPoissonDefectBound_nonneg α).trans (le_max_left _ _)
  calc
    _ ≤ max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*
        ‖higherInteriorGlobalFlatSource hS hα0 hα1.le q‖ := norm_globalSymmetricPoissonDefectSource_le hα0 hα1 _
    _ ≤ max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*
        ((14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))*‖q‖) :=
      mul_le_mul_of_nonneg_left (norm_higherInteriorGlobalFlatSource_le hS hα0 hα1.le q) hC
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
