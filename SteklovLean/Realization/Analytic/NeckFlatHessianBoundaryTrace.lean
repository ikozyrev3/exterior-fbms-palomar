module

public import SteklovLean.Realization.Analytic.NeckGlobalCircleTrace
public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricDefectHolderSource

@[expose] public section

/-! Actual Holder boundary data whose moments are the whole-line Green Hessian amplitudes. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_16a0ccfc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalFlatHessianBoundarySource {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) : Source GlobalAngularCylinder α :=
  globalSymmetricPoissonDefectSource hα0 hα1 q-q

def globalFlatHessianBoundaryTrace {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) : Source (AddCircle (2*Real.pi)) α :=
  globalCircleTraceCLM α s (globalFlatHessianBoundarySource hα0 hα1 q)

theorem globalFlatHessianBoundaryTrace_values {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) (θ : AddCircle (2*Real.pi)) :
    values (globalFlatHessianBoundaryTrace hα0 hα1 q s) θ =
      globalSymmetricPoissonDefect q s θ-values q (s,θ) := by
  change values (globalSymmetricPoissonDefectSource hα0 hα1 q) (s,θ)-values q (s,θ) = _
  rw [values_globalSymmetricPoissonDefectSource]

theorem norm_globalFlatHessianBoundaryTrace_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) :
    ‖globalFlatHessianBoundaryTrace hα0 hα1 q s‖ ≤
      (max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*‖q‖ := by
  apply (norm_globalCircleTraceCLM_apply_le s _).trans
  change ‖globalSymmetricPoissonDefectSource hα0 hα1 q-q‖ ≤ _
  calc
    _ ≤ ‖globalSymmetricPoissonDefectSource hα0 hα1 q‖+‖q‖ := norm_sub_le _ _
    _ ≤ max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*‖q‖+‖q‖ :=
      add_le_add (norm_globalSymmetricPoissonDefectSource_le hα0 hα1 q) le_rfl
    _ = _ := by ring

theorem globalFlatHessianBoundaryTrace_map {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) :
    sourceToContinuousCLM α (globalFlatHessianBoundaryTrace hα0 hα1 q s) =
      globalSymmetricPoissonDefect q s-globalSourceAngularSlice q s := by
  ext θ
  exact globalFlatHessianBoundaryTrace_values hα0 hα1 q s θ

theorem globalFlatHessianBoundaryTrace_moment {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) (sine : Bool) {n : ℕ} (hn : 0 < n) :
    continuousAngularMomentCLM sine (n : ℤ) (sourceToContinuousCLM α (globalFlatHessianBoundaryTrace hα0 hα1 q s)) =
      (n : ℝ)^2*wholeLineFlatGreen (n : ℝ) (globalSourceMomentBounded q sine (n : ℤ)) s := by
  rw [globalFlatHessianBoundaryTrace_map,map_sub,globalSymmetricPoissonDefect_moment_eq_second_deriv hα0 q s sine hn]
  have h := wholeLineFlatGreen_equation (show 0 < (n : ℝ) by exact_mod_cast hn)
    (globalSourceMomentBounded q sine (n : ℤ)) s
  change deriv (deriv (wholeLineFlatGreen (n : ℝ) (globalSourceMomentBounded q sine (n : ℤ)))) s-
    globalSourceMomentBounded q sine (n : ℤ) s = _
  linarith

end Steklov.Realization.Analytic.Neck
