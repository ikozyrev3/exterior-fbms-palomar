module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularShift
public import SteklovLean.Realization.Analytic.Holder.KernelShiftPowerIntegral
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedContinuity

@[expose] public section

/-! Genuine near/far angular differences of the original mixed source integral. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_ee0f59e1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_globalPoissonMixedDefect_angle_sub_near_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {d a b : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hr : (1 : ℝ)/2 ≤ Real.exp (-d)) (hab : a ≤ b) :
    |globalPoissonMixedDefect q s d (b : AddCircle (2*Real.pi))-
      globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi))| ≤ 24*‖q‖*(b-a)*d^((α : ℝ)-2) := by
  have hb := abs_circlePoissonAngularValue_log_angle_sub_near_le hd hd1 hr hab
    (globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d))
  unfold globalPoissonMixedDefect
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (((24/d^2)*‖globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)‖)*(b-a))/2 :=
      div_le_div_of_nonneg_right hb (by norm_num)
    _ ≤ (((24/d^2)*(2*‖q‖*d^(α : ℝ)))*(b-a))/2 := by
      gcongr
      exact norm_globalSourceAngular_left_sub_right_le q s hd
    _ = _ := by rw [Real.rpow_sub hd,Real.rpow_two]; ring

theorem abs_globalPoissonMixedDefect_angle_sub_far_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {d a b : ℝ} (hd : 0 < d)
    (hr : Real.exp (-d) ≤ (1 : ℝ)/2) (hab : a ≤ b) :
    |globalPoissonMixedDefect q s d (b : AddCircle (2*Real.pi))-
      globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi))| ≤ 288*‖q‖*(b-a)*Real.exp (-d) := by
  have hb := abs_circlePoissonAngularValue_log_angle_sub_far_le hd hr hab
    (globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d))
  have hq : ‖globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)‖ ≤ 2*‖q‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_globalSourceAngularSlice_le q (s-d))
      (norm_globalSourceAngularSlice_le q (s+d))).trans_eq (by ring))
  unfold globalPoissonMixedDefect
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ((288*Real.exp (-d)*‖globalSourceAngularSlice q (s-d)-globalSourceAngularSlice q (s+d)‖)*(b-a))/2 :=
      div_le_div_of_nonneg_right hb (by norm_num)
    _ ≤ ((288*Real.exp (-d)*(2*‖q‖))*(b-a))/2 := by gcongr
    _ = _ := by ring

theorem intervalIntegrable_globalPoissonMixedDefect_interval {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (θ : AddCircle (2*Real.pi)) :
    IntervalIntegrable (fun d => globalPoissonMixedDefect q s d θ) volume a b :=
  ((continuousOn_globalPoissonMixedDefect_increment q s θ).mono (fun _ hd => ha.trans_le hd.1)).intervalIntegrable_of_Icc hab

theorem integral_abs_globalPoissonMixedDefect_angle_sub_near_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s a : ℝ) {h L : ℝ} (hh : 0 < h) (hL : h ≤ L) (hLlog : L ≤ Real.log 2) :
    (∫ d in h..L, |globalPoissonMixedDefect q s d ((a+h) : AddCircle (2*Real.pi))-
      globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi))|) ≤ 24*‖q‖*h^(α : ℝ)/(1-(α : ℝ)) := by
  have hi := (intervalIntegrable_globalPoissonMixedDefect_interval q s hh hL ((a+h) : AddCircle (2*Real.pi))).sub
    (intervalIntegrable_globalPoissonMixedDefect_interval q s hh hL (a : AddCircle (2*Real.pi)))
  have hpower : ContinuousOn (fun d : ℝ => d^((α : ℝ)-2)) (Icc h L) :=
    continuousOn_id.rpow_const (fun d hd => Or.inl (ne_of_gt (hh.trans_le hd.1)))
  have hp : IntervalIntegrable (fun d : ℝ => 24*‖q‖*h*d^((α : ℝ)-2)) volume h L :=
    (hpower.const_mul (24*‖q‖*h)).intervalIntegrable_of_Icc hL
  have hb : ∀ d ∈ Icc h L,
      |globalPoissonMixedDefect q s d ((a+h) : AddCircle (2*Real.pi))-
        globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi))| ≤ 24*‖q‖*h*d^((α : ℝ)-2) := by
    intro d hd
    have hr : (1 : ℝ)/2 ≤ Real.exp (-d) := by
      calc
        _ = Real.exp (-(Real.log 2)) := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hd.2])
    have hd1 : d ≤ 1 := by linarith [hd.2,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa only [show a+h-a=h by ring] using!
      abs_globalPoissonMixedDefect_angle_sub_near_le q s (hh.trans_le hd.1) hd1 hr (show a ≤ a+h by linarith)
  calc
    _ ≤ ∫ d in h..L, 24*‖q‖*h*d^((α : ℝ)-2) := intervalIntegral.integral_mono_on hL hi.abs hp hb
    _ = (24*‖q‖)*(h*(∫ d in h..L, d^((α : ℝ)-2))) := by rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ (24*‖q‖)*(h^(α : ℝ)/(1-(α : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_integral_shift_power_le hα1 hh hL) (by positivity)
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
