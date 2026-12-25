module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonNearRadialHolder

@[expose] public section

/-! Genuine global radial Holder control of the full continuous-circle Poisson defect. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_84d653a0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonRadialHolderConstant (α : ℝ≥0) : ℝ :=
  globalPoissonNearRadialConstant α (Real.log 2)+160*Real.exp (-(Real.log 2))+
    2*globalPoissonDefectBound α/(Real.log 2/3)^(α : ℝ)

theorem globalPoissonNearRadialConstant_nonneg {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {L : ℝ} (hL : 0 < L) : 0 ≤ globalPoissonNearRadialConstant α L := by
  unfold globalPoissonNearRadialConstant
  positivity

theorem norm_globalPoissonRadialNearIntegral_sub_holder_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α) (s : ℝ)
    {L h : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hLlog : L ≤ Real.log 2)
    (hh : 0 < h) (hhL : h ≤ L/3) :
    ‖globalPoissonRadialNearIntegral q L (s+h)-globalPoissonRadialNearIntegral q L s‖ ≤
      globalPoissonNearRadialConstant α L*‖q‖*h^(α : ℝ) := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg
    (globalPoissonNearRadialConstant_nonneg hα0 hα1 hL) (norm_nonneg q)) (by positivity))).mpr
  intro θ
  simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs,
    globalPoissonRadialNearIntegral_value hα0 q (s+h) hL.le θ,
    globalPoissonRadialNearIntegral_value hα0 q s hL.le θ] using!
    abs_integral_globalPoissonRadialDefect_near_sub_le hα0 hα1 q s hL hL1 hLlog hh hhL θ

theorem norm_globalPoissonRadialDefectBochner_small_shift_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α) (s : ℝ)
    {h : ℝ} (hh : 0 < h) (hhL : h ≤ Real.log 2/3) :
    ‖globalPoissonRadialDefectBochner q (s+h)-globalPoissonRadialDefectBochner q s‖ ≤
      (globalPoissonNearRadialConstant α (Real.log 2)+160*Real.exp (-(Real.log 2)))*‖q‖*h^(α : ℝ) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hL1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [globalPoissonRadialDefectBochner_eq_near_add_tail hα0 q hL.le (s+h),
    globalPoissonRadialDefectBochner_eq_near_add_tail hα0 q hL.le s]
  have he : (globalPoissonRadialNearIntegral q (Real.log 2) (s+h)+globalPoissonRadialFarTail q (Real.log 2) (s+h))-
      (globalPoissonRadialNearIntegral q (Real.log 2) s+globalPoissonRadialFarTail q (Real.log 2) s) =
      (globalPoissonRadialNearIntegral q (Real.log 2) (s+h)-globalPoissonRadialNearIntegral q (Real.log 2) s)+
      (globalPoissonRadialFarTail q (Real.log 2) (s+h)-globalPoissonRadialFarTail q (Real.log 2) s) := by abel
  rw [he]
  have hn := norm_globalPoissonRadialNearIntegral_sub_holder_le hα0 hα1 q s hL hL1 le_rfl hh hhL
  have ht := norm_globalPoissonRadialFarTail_sub_le hα0 q le_rfl (s+h) s
  simp only [show s+h-s=h by ring,abs_of_pos hh] at ht
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ globalPoissonNearRadialConstant α (Real.log 2)*‖q‖*h^(α : ℝ)+
        160*Real.exp (-(Real.log 2))*‖q‖*h^(α : ℝ) := add_le_add hn ht
    _ = _ := by ring

theorem norm_globalPoissonRadialDefectBochner_shift_holder_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α) (s : ℝ)
    {h : ℝ} (hh : 0 < h) :
    ‖globalPoissonRadialDefectBochner q (s+h)-globalPoissonRadialDefectBochner q s‖ ≤
      globalPoissonRadialHolderConstant α*‖q‖*h^(α : ℝ) := by
  have hL : 0 < Real.log 2/3 := div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num)
  have hbase : 0 ≤ globalPoissonNearRadialConstant α (Real.log 2)+160*Real.exp (-(Real.log 2)) :=
    add_nonneg (globalPoissonNearRadialConstant_nonneg hα0 hα1 (by linarith)) (by positivity)
  have hrest : 0 ≤ 2*globalPoissonDefectBound α/(Real.log 2/3)^(α : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (globalPoissonDefectBound_nonneg α)) (by positivity)
  by_cases hsmall : h ≤ Real.log 2/3
  · exact (norm_globalPoissonRadialDefectBochner_small_shift_le hα0 hα1 q s hh hsmall).trans
      (by
        have hc : globalPoissonNearRadialConstant α (Real.log 2)+160*Real.exp (-(Real.log 2)) ≤
            globalPoissonRadialHolderConstant α := by unfold globalPoissonRadialHolderConstant; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg q)) (by positivity))
  · have hp : (Real.log 2/3)^(α : ℝ) ≤ h^(α : ℝ) :=
      Real.rpow_le_rpow hL.le (le_of_not_ge hsmall) α.property
    have hratio : (1 : ℝ) ≤ h^(α : ℝ)/(Real.log 2/3)^(α : ℝ) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr (by simpa only [one_mul] using hp)
    calc
      _ ≤ ‖globalPoissonRadialDefectBochner q (s+h)‖+‖globalPoissonRadialDefectBochner q s‖ := norm_sub_le _ _
      _ ≤ globalPoissonDefectBound α*‖q‖+globalPoissonDefectBound α*‖q‖ :=
        add_le_add (norm_globalPoissonRadialDefectBochner_le hα0 q (s+h)) (norm_globalPoissonRadialDefectBochner_le hα0 q s)
      _ = (2*globalPoissonDefectBound α*‖q‖)*1 := by ring
      _ ≤ (2*globalPoissonDefectBound α*‖q‖)*(h^(α : ℝ)/(Real.log 2/3)^(α : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity [globalPoissonDefectBound_nonneg α])
      _ = (2*globalPoissonDefectBound α/(Real.log 2/3)^(α : ℝ))*‖q‖*h^(α : ℝ) := by ring
      _ ≤ globalPoissonRadialHolderConstant α*‖q‖*h^(α : ℝ) := by
        unfold globalPoissonRadialHolderConstant
        gcongr
        linarith

theorem norm_globalPoissonRadialDefectBochner_sub_holder_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α) (s t : ℝ) :
    ‖globalPoissonRadialDefectBochner q s-globalPoissonRadialDefectBochner q t‖ ≤
      globalPoissonRadialHolderConstant α*‖q‖*|s-t|^(α : ℝ) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have h := norm_globalPoissonRadialDefectBochner_shift_holder_le hα0 hα1 q s (sub_pos.mpr hst)
    simpa only [add_sub_cancel,show s+(t-s)=t by ring,abs_of_neg (sub_neg.mpr hst),neg_sub,norm_sub_rev] using! h
  · simp only [sub_self,norm_zero,abs_zero,Real.zero_rpow (ne_of_gt hα0),mul_zero,le_refl]
  · have h := norm_globalPoissonRadialDefectBochner_shift_holder_le hα0 hα1 q t (sub_pos.mpr hts)
    simpa only [show t+(s-t)=s by ring,abs_of_pos (sub_pos.mpr hts)] using! h

end Steklov.Realization.Analytic.Neck
