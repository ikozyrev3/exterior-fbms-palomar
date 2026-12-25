module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonJointHolder
public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricPoissonDefect

@[expose] public section

/-! Actual bounded Holder carrier of the symmetric Green Hessian contribution. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_b836cd73_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalSymmetricPoissonDefectSource {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) : Source GlobalAngularCylinder α :=
  (1/2 : ℝ) • (globalPoissonRadialDefectSource hα0 hα1 q+
    globalReflectionSource (globalPoissonRadialDefectSource hα0 hα1 (globalReflectionSource q)))

theorem values_globalSymmetricPoissonDefectSource {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (p : GlobalAngularCylinder) :
    values (globalSymmetricPoissonDefectSource hα0 hα1 q) p = globalSymmetricPoissonDefect q p.1 p.2 := by
  rcases p with ⟨s,θ⟩
  change (1/2 : ℝ)*(values (globalPoissonRadialDefectSource hα0 hα1 q) (s,θ)+
    values (globalPoissonRadialDefectSource hα0 hα1 (globalReflectionSource q)) (-s,θ)) = _
  rw [values_globalPoissonRadialDefectSource,values_globalPoissonRadialDefectSource]
  rfl

theorem norm_globalSymmetricPoissonDefectSource_le {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) :
    ‖globalSymmetricPoissonDefectSource hα0 hα1 q‖ ≤
      max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*‖q‖ := by
  have hC : 0 ≤ max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α) :=
    (globalPoissonDefectBound_nonneg α).trans (le_max_left _ _)
  have h0 := norm_globalPoissonRadialDefectSource_le hα0 hα1 q
  have h1 := (norm_globalReflectionSource_le
    (globalPoissonRadialDefectSource hα0 hα1 (globalReflectionSource q))).trans
      ((norm_globalPoissonRadialDefectSource_le hα0 hα1 (globalReflectionSource q)).trans
        (mul_le_mul_of_nonneg_left (norm_globalReflectionSource_le q) hC))
  unfold globalSymmetricPoissonDefectSource
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  calc
    _ ≤ (1/2 : ℝ)*(‖globalPoissonRadialDefectSource hα0 hα1 q‖+
        ‖globalReflectionSource (globalPoissonRadialDefectSource hα0 hα1 (globalReflectionSource q))‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1/2 : ℝ)*(max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*‖q‖+
        max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*‖q‖) :=
      mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by norm_num)
    _ = _ := by ring

theorem abs_globalSymmetricPoissonDefect_joint_sub_holder_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α)
    (p z : GlobalAngularCylinder) :
    |globalSymmetricPoissonDefect q p.1 p.2-globalSymmetricPoissonDefect q z.1 z.2| ≤
      max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*‖q‖*(dist p z)^(α : ℝ) := by
  have h := values_holder_bound (globalSymmetricPoissonDefectSource hα0 hα1 q) p z
  rw [values_globalSymmetricPoissonDefectSource,values_globalSymmetricPoissonDefectSource] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_globalSymmetricPoissonDefectSource_le hα0 hα1 q) (by positivity))

end Steklov.Realization.Analytic.Neck
