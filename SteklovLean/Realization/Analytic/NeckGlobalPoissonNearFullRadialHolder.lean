module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonNearAngularHolder
public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricDefectRadialHolder

@[expose] public section

/-! The fixed log(2) singular near integral has full radial Holder control,
by its exact decomposition as full integral minus the smooth tail. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_3b5f33cc_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def globalPoissonFixedNearRadialConstant (α : ℝ≥0) : ℝ :=
  globalPoissonRadialHolderConstant α+160*Real.exp (-(Real.log 2))

theorem globalPoissonFixedNearRadialConstant_nonneg {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    0≤globalPoissonFixedNearRadialConstant α :=
  add_nonneg (globalPoissonRadialHolderConstant_nonneg hα hα1) (by positivity)

theorem norm_globalPoissonFixedNear_sub_radial_holder {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (q : Source GlobalAngularCylinder α) (s t : ℝ) :
    ‖globalPoissonRadialNearIntegral q (Real.log 2) s-globalPoissonRadialNearIntegral q (Real.log 2) t‖≤
      globalPoissonFixedNearRadialConstant α*‖q‖*|s-t|^(α : ℝ) := by
  have hL : 0≤Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  have he : globalPoissonRadialNearIntegral q (Real.log 2) s-globalPoissonRadialNearIntegral q (Real.log 2) t=
      (globalPoissonRadialDefectBochner q s-globalPoissonRadialDefectBochner q t)-
      (globalPoissonRadialFarTail q (Real.log 2) s-globalPoissonRadialFarTail q (Real.log 2) t) := by
    rw [globalPoissonRadialDefectBochner_eq_near_add_tail hα q hL s,
      globalPoissonRadialDefectBochner_eq_near_add_tail hα q hL t]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add
    (norm_globalPoissonRadialDefectBochner_sub_holder_le hα hα1 q s t)
    (norm_globalPoissonRadialFarTail_sub_le hα q le_rfl s t)).trans_eq
      (by unfold globalPoissonFixedNearRadialConstant; ring))

end Steklov.Realization.Analytic.Neck
