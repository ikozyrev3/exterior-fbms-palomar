module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularFarBound
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularNormBound
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefect

@[expose] public section

/-! Actual angular Poisson derivative applied to the genuine left-right source difference. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_00418525_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonMixedDefect {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s d : ℝ)
    (θ : AddCircle (2*Real.pi)) : ℝ :=
  circlePoissonAngularValue (Real.exp (-d))
    (globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)) θ/2

theorem norm_globalSourceAngular_left_sub_right_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) :
    ‖globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)‖ ≤ 2*‖q‖*d^(α : ℝ) := by
  have h0 : ‖globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q s‖ ≤ ‖q‖*d^(α : ℝ) := by
    simpa only [show s-d-s = -d by ring,abs_neg,abs_of_pos hd] using
      norm_globalSourceAngularSlice_sub_le q (s-d) s
  have h1 : ‖globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)‖ ≤ ‖q‖*d^(α : ℝ) := by
    simpa only [show s-(s+d) = -d by ring,abs_neg,abs_of_pos hd] using
      norm_globalSourceAngularSlice_sub_le q s (s+d)
  have he : globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d) =
      (globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q s)+
        (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)) := by abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h0 h1).trans_eq (by ring))

theorem inv_one_sub_exp_neg_le_two_div {d : ℝ} (hd : 0 < d) (hr : (1 : ℝ)/2 ≤ Real.exp (-d)) :
    1/(1-Real.exp (-d)) ≤ 2/d := by
  have hden : 0 < 1-Real.exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  calc
    _ ≤ (2*Real.exp (-d))/(1-Real.exp (-d)) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    _ = 2*(Real.exp (-d)/(1-Real.exp (-d))) := by ring
    _ ≤ 2*(1/d) := mul_le_mul_of_nonneg_left (exp_neg_div_one_sub_exp_neg_le_inv hd) (by norm_num)
    _ = _ := by ring

theorem abs_globalPoissonMixedDefect_near_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hd : 0 < d) (hr : (1 : ℝ)/2 ≤ Real.exp (-d))
    (θ : AddCircle (2*Real.pi)) : |globalPoissonMixedDefect q s d θ| ≤ 2*‖q‖*d^((α : ℝ)-1) := by
  have hr1 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 := abs_circlePoissonAngularValue_le_norm (Real.exp_pos _).le hr1
    (globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)) θ
  have h1 := norm_globalSourceAngular_left_sub_right_le q s hd
  unfold globalPoissonMixedDefect
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (‖globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)‖/(1-Real.exp (-d)))/2 :=
      div_le_div_of_nonneg_right h0 (by norm_num)
    _ ≤ ((2*‖q‖*d^(α : ℝ))/(1-Real.exp (-d)))/2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 (by linarith)) (by norm_num)
    _ = ((1/(1-Real.exp (-d)))*(2*‖q‖*d^(α : ℝ)))/2 := by ring
    _ ≤ ((2/d)*(2*‖q‖*d^(α : ℝ)))/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_one_sub_exp_neg_le_two_div hd hr) (by positivity)) (by norm_num)
    _ = _ := by rw [Real.rpow_sub hd,Real.rpow_one]; ring

theorem abs_globalPoissonMixedDefect_far_le {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s : ℝ) {d : ℝ} (hr : Real.exp (-d) ≤ (1 : ℝ)/2) (θ : AddCircle (2*Real.pi)) :
    |globalPoissonMixedDefect q s d θ| ≤ 32*‖q‖*Real.exp (-d) := by
  have h0 := abs_circlePoissonAngularValue_le_small_radius (Real.exp_pos _).le hr
    (globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)) θ
  have h1 : ‖globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)‖ ≤ 2*‖q‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_globalSourceAngularSlice_le q (s-d))
      (norm_globalSourceAngularSlice_le q (s+d))).trans_eq (by ring))
  unfold globalPoissonMixedDefect
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_div_of_nonneg_right
    (h0.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) (by norm_num)).trans_eq (by ring)

end Steklov.Realization.Analytic.Neck
