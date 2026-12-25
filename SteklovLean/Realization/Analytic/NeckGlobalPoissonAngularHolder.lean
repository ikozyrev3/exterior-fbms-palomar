module

public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonAngularTail
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonNearAngularHolder

@[expose] public section

/-! Genuine same-exponent angular Holder estimate of the full radial defect on the quotient circle. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_6a8678d8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonAngularHolderConstant (α : ℝ≥0) : ℝ :=
  8/(α : ℝ)+24/(1-(α : ℝ))+1360*Real.exp (-(Real.log 2))+
    2*globalPoissonDefectBound α/(Real.log 2)^(α : ℝ)

theorem globalPoissonAngularHolderConstant_nonneg {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) : 0 ≤ globalPoissonAngularHolderConstant α := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hC := globalPoissonDefectBound_nonneg α
  unfold globalPoissonAngularHolderConstant
  positivity

theorem abs_globalPoissonRadialDefectBochner_angle_shift_holder_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α) (s a : ℝ)
    {h : ℝ} (hh : 0 < h) :
    |globalPoissonRadialDefectBochner q s ((a+h) : AddCircle (2*Real.pi))-
      globalPoissonRadialDefectBochner q s (a : AddCircle (2*Real.pi))| ≤
      globalPoissonAngularHolderConstant α*‖q‖*h^(α : ℝ) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hL1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbase : 0 ≤ 8/(α : ℝ)+24/(1-(α : ℝ))+1360*Real.exp (-(Real.log 2)) := by positivity
  have hrest : 0 ≤ 2*globalPoissonDefectBound α/(Real.log 2)^(α : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (globalPoissonDefectBound_nonneg α)) (by positivity)
  by_cases hsmall : h ≤ Real.log 2
  · have hn := abs_globalPoissonRadialNearIntegral_angle_sub_le hα0 hα1 q s a hh hsmall le_rfl
    have ht := abs_globalPoissonRadialFarTail_angle_sub_le hα0 q s (L := Real.log 2) le_rfl (show a ≤ a+h by linarith)
    rw [show a+h-a=h by ring] at ht
    have hhpow : h ≤ h^(α : ℝ) := Real.self_le_rpow_of_le_one hh.le (hsmall.trans hL1) hα1.le
    have ht' := ht.trans (mul_le_mul_of_nonneg_left hhpow
      (by positivity : 0 ≤ 1360*Real.exp (-(Real.log 2))*‖q‖))
    rw [globalPoissonRadialDefectBochner_eq_near_add_tail hα0 q hL.le s]
    simp only [ContinuousMap.add_apply]
    have he : globalPoissonRadialNearIntegral q (Real.log 2) s ((a+h) : AddCircle (2*Real.pi))+
        globalPoissonRadialFarTail q (Real.log 2) s ((a+h) : AddCircle (2*Real.pi))-
        (globalPoissonRadialNearIntegral q (Real.log 2) s (a : AddCircle (2*Real.pi))+
          globalPoissonRadialFarTail q (Real.log 2) s (a : AddCircle (2*Real.pi))) =
        (globalPoissonRadialNearIntegral q (Real.log 2) s ((a+h) : AddCircle (2*Real.pi))-
          globalPoissonRadialNearIntegral q (Real.log 2) s (a : AddCircle (2*Real.pi)))+
        (globalPoissonRadialFarTail q (Real.log 2) s ((a+h) : AddCircle (2*Real.pi))-
          globalPoissonRadialFarTail q (Real.log 2) s (a : AddCircle (2*Real.pi))) := by ring
    rw [he]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (8/(α : ℝ)+24/(1-(α : ℝ)))*‖q‖*h^(α : ℝ)+1360*Real.exp (-(Real.log 2))*‖q‖*h^(α : ℝ) := add_le_add hn ht'
      _ = (8/(α : ℝ)+24/(1-(α : ℝ))+1360*Real.exp (-(Real.log 2)))*‖q‖*h^(α : ℝ) := by ring
      _ ≤ globalPoissonAngularHolderConstant α*‖q‖*h^(α : ℝ) := by
        have hc : 8/(α : ℝ)+24/(1-(α : ℝ))+1360*Real.exp (-(Real.log 2)) ≤
            globalPoissonAngularHolderConstant α := by unfold globalPoissonAngularHolderConstant; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg q)) (by positivity)
  · have hp : (Real.log 2)^(α : ℝ) ≤ h^(α : ℝ) :=
      Real.rpow_le_rpow hL.le (le_of_not_ge hsmall) α.property
    have hratio : (1 : ℝ) ≤ h^(α : ℝ)/(Real.log 2)^(α : ℝ) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr (by simpa only [one_mul] using hp)
    have hv (θ : AddCircle (2*Real.pi)) : |globalPoissonRadialDefectBochner q s θ| ≤ globalPoissonDefectBound α*‖q‖ :=
      (ContinuousMap.norm_coe_le_norm _ θ).trans (norm_globalPoissonRadialDefectBochner_le hα0 q s)
    calc
      _ ≤ |globalPoissonRadialDefectBochner q s ((a+h) : AddCircle (2*Real.pi))|+
          |globalPoissonRadialDefectBochner q s (a : AddCircle (2*Real.pi))| := abs_sub _ _
      _ ≤ globalPoissonDefectBound α*‖q‖+globalPoissonDefectBound α*‖q‖ := add_le_add (hv _) (hv _)
      _ = (2*globalPoissonDefectBound α*‖q‖)*1 := by ring
      _ ≤ (2*globalPoissonDefectBound α*‖q‖)*(h^(α : ℝ)/(Real.log 2)^(α : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity [globalPoissonDefectBound_nonneg α])
      _ = (2*globalPoissonDefectBound α/(Real.log 2)^(α : ℝ))*‖q‖*h^(α : ℝ) := by ring
      _ ≤ globalPoissonAngularHolderConstant α*‖q‖*h^(α : ℝ) := by
        have hc : 2*globalPoissonDefectBound α/(Real.log 2)^(α : ℝ) ≤ globalPoissonAngularHolderConstant α := by
          unfold globalPoissonAngularHolderConstant
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg q)) (by positivity)

theorem abs_globalPoissonRadialDefectBochner_angle_sub_real_holder_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α) (s a b : ℝ) :
    |globalPoissonRadialDefectBochner q s (a : AddCircle (2*Real.pi))-
      globalPoissonRadialDefectBochner q s (b : AddCircle (2*Real.pi))| ≤
      globalPoissonAngularHolderConstant α*‖q‖*|a-b|^(α : ℝ) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h := abs_globalPoissonRadialDefectBochner_angle_shift_holder_le hα0 hα1 q s a (sub_pos.mpr hab)
    have he : (a : AddCircle (2*Real.pi))+((b-a : ℝ) : AddCircle (2*Real.pi)) = (b : AddCircle (2*Real.pi)) := by
      change ((a+(b-a) : ℝ) : AddCircle (2*Real.pi)) = _
      congr 1
      ring
    rw [he] at h
    rw [abs_sub_comm]
    simpa only [abs_of_neg (sub_neg.mpr hab),neg_sub] using! h
  · simp only [sub_self,abs_zero,Real.zero_rpow (ne_of_gt hα0),mul_zero,le_refl]
  · have h := abs_globalPoissonRadialDefectBochner_angle_shift_holder_le hα0 hα1 q s b (sub_pos.mpr hba)
    have he : (b : AddCircle (2*Real.pi))+((a-b : ℝ) : AddCircle (2*Real.pi)) = (a : AddCircle (2*Real.pi)) := by
      change ((b+(a-b) : ℝ) : AddCircle (2*Real.pi)) = _
      congr 1
      ring
    rw [he] at h
    simpa only [abs_of_pos (sub_pos.mpr hba)] using! h

theorem abs_globalPoissonRadialDefectBochner_angle_sub_holder_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α) (s : ℝ)
    (θ φ : AddCircle (2*Real.pi)) :
    |globalPoissonRadialDefectBochner q s θ-globalPoissonRadialDefectBochner q s φ| ≤
      globalPoissonAngularHolderConstant α*‖q‖*(dist θ φ)^(α : ℝ) := by
  obtain ⟨h,hh,hdist⟩ := exists_circle_difference_lift θ φ
  let a := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) φ).val
  have ha : (a : AddCircle (2*Real.pi)) = φ := AddCircle.coe_equivIoc (p := 2*Real.pi) (a := -Real.pi) (y := φ)
  have hθ : ((a+h : ℝ) : AddCircle (2*Real.pi)) = θ := by
    change (a : AddCircle (2*Real.pi))+(h : AddCircle (2*Real.pi)) = θ
    rw [ha]
    exact (sub_eq_iff_eq_add.mp hh).symm
  have hb := abs_globalPoissonRadialDefectBochner_angle_sub_real_holder_le hα0 hα1 q s (a+h) a
  rw [hθ,ha,show a+h-a=h by ring,hdist] at hb
  exact hb

end Steklov.Realization.Analytic.Neck
