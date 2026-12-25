module

public import SteklovLean.Realization.Analytic.NeckHigherClosedRadialHessian

@[expose] public section

/-! Genuine closed Holder angular Hessian, with zero endpoint values and original weak identification. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_95b78cb8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem higherInteriorGlobalFlatSource_on_neck {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) (p : AngularCylinder S) :
    values (higherInteriorGlobalFlatSource hS hα0 hα1 q) (p.1.val,p.2) = values (higherAngularFlatSource hS hα0 hα1 q) p :=
  neckGlobalSourceExtensionCLM_on_neck (show 0 ≤ S by linarith) α _ p

def higherClosedAngularHessianSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : AngularSource S α :=
  higherAngularFlatSource hS hα0 hα1.le q-higherClosedRadialHessianSource hS hα0 hα1 q

theorem norm_higherClosedAngularHessianSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherClosedAngularHessianSource hS hα0 hα1 q‖ ≤
      ((1+max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+
        4*poissonJointHolderConstant α*(max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1))*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖ := by
  unfold higherClosedAngularHessianSource
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))*‖q‖+
      ((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+
        4*poissonJointHolderConstant α*(max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1))*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖ :=
      add_le_add (norm_higherAngularFlatSource_le hS hα0 hα1.le q) (norm_higherClosedRadialHessianSource_le hS hα0 hα1 q)
    _ = _ := by ring

theorem higherClosedAngularHessianSource_value_interior {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (p : AngularCylinder S)
    (hp : p.1.val ∈ Ioo (-S) S) :
    values (higherClosedAngularHessianSource hS hα0 hα1 q) p =
      globalFlatInteriorAngularContribution S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) p.1.val p.2 := by
  change values (higherAngularFlatSource hS hα0 hα1.le q) p-values (higherClosedRadialHessianSource hS hα0 hα1 q) p = _
  rw [← higherInteriorGlobalFlatSource_on_neck hS hα0 hα1.le q p,
    higherClosedRadialHessianSource_value_interior hS hα0 hα1 q p hp]
  rfl


end Steklov.Realization.Analytic.Neck
