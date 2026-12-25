module

public import SteklovLean.Realization.Analytic.NeckBoundaryPoissonCoupling
public import SteklovLean.Realization.Analytic.NeckHigherHessianBoundaryTrace

@[expose] public section

/-! Exact coupled Poisson densities for the original higher Hessian boundary data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_7b6d7ed6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def higherHessianMeanZeroBoundaryTrace {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (s : ℝ) : CircleHolderMeanZero α :=
  ⟨higherHessianBoundaryTrace hS hα0 hα1 q s,by
    change continuousAngularMomentCLM false 0 (sourceToContinuousCLM α (higherHessianBoundaryTrace hS hα0 hα1 q s)) = 0
    simpa only [Nat.cast_zero] using! higherHessianBoundaryTrace_low_moment hS hα0 hα1 q s false ⟨0,by decide⟩⟩

def higherHessianBoundaryDataPair {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : CircleHolderMeanZeroPair α :=
  (higherHessianMeanZeroBoundaryTrace hS hα0 hα1 q (-S),higherHessianMeanZeroBoundaryTrace hS hα0 hα1 q S)

def higherHessianBoundaryDensityPair {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : CircleHolderMeanZeroPair α :=
  neckBoundaryPoissonInverseCLM hS α (higherHessianBoundaryDataPair hS hα0 hα1 q)

theorem norm_higherHessianBoundaryDensityPair_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherHessianBoundaryDensityPair hS hα0 hα1 q‖ ≤
      (2*((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))))*‖q‖ := by
  have hd : ‖higherHessianBoundaryDataPair hS hα0 hα1 q‖ ≤
      ((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖ := by
    change max ‖higherHessianBoundaryTrace hS hα0 hα1 q (-S)‖ ‖higherHessianBoundaryTrace hS hα0 hα1 q S‖ ≤ _
    exact max_le (norm_higherHessianBoundaryTrace_le hS hα0 hα1 q (-S)) (norm_higherHessianBoundaryTrace_le hS hα0 hα1 q S)
  calc
    _ ≤ 2*‖higherHessianBoundaryDataPair hS hα0 hα1 q‖ := norm_neckBoundaryPoissonInverse_apply_le hS α _
    _ ≤ 2*(((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖) :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := by ring


end Steklov.Realization.Analytic.Neck
