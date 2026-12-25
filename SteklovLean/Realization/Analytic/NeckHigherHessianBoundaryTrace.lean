module

public import SteklovLean.Realization.Analytic.NeckFlatHessianBoundaryTrace
public import SteklovLean.Realization.Analytic.NeckHigherSymmetricRadialHolder
public import SteklovLean.Realization.Analytic.NeckHolderReflection

@[expose] public section

/-! Actual endpoint data of the original higher boundary Hessian correction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_83290db8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def higherHessianBoundaryTrace {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : ℝ) :
    Source (AddCircle (2*Real.pi)) α :=
  globalFlatHessianBoundaryTrace hα0 hα1 (higherInteriorGlobalFlatSource hS hα0 hα1.le q) s

theorem norm_higherHessianBoundaryTrace_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : ℝ) :
    ‖higherHessianBoundaryTrace hS hα0 hα1 q s‖ ≤
      ((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖ := by
  have hC : 0 ≤ max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1 := by
    have := (globalPoissonDefectBound_nonneg α).trans (le_max_left _ (globalPoissonJointHolderConstant α))
    linarith
  calc
    _ ≤ (max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        ‖higherInteriorGlobalFlatSource hS hα0 hα1.le q‖ := norm_globalFlatHessianBoundaryTrace_le hα0 hα1 _ s
    _ ≤ (max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        ((14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))*‖q‖) :=
      mul_le_mul_of_nonneg_left (norm_higherInteriorGlobalFlatSource_le hS hα0 hα1.le q) hC
    _ = _ := by ring

theorem higherHessianBoundaryTrace_low_moment {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    (s : ℝ) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ) (sourceToContinuousCLM α (higherHessianBoundaryTrace hS hα0 hα1 q s)) = 0 := by
  rw [higherHessianBoundaryTrace,globalFlatHessianBoundaryTrace_map,map_sub]
  have hq (t : ℝ) : continuousAngularMomentCLM sine (n.val : ℤ)
      (globalSourceAngularSlice (higherInteriorGlobalFlatSource hS hα0 hα1.le q) t) = 0 :=
    higherFlatContinuedSource_low_moment hS hα0 hα1.le q t sine n
  rw [globalSymmetricPoissonDefect_low_of_source hα0 _ s sine n hq,hq s,sub_self]


end Steklov.Realization.Analytic.Neck
