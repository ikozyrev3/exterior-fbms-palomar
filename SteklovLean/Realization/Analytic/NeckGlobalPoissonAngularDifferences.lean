module

public import SteklovLean.Realization.Analytic.Holder.CircleLogPoissonRadialAngleFar
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDifferenceDecomposition

@[expose] public section

/-! Quantitative angular differences of the actual source-dependent radial defect. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_abecea6f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_globalPoissonRadialDefect_angle_sub_near_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {d a b : ℝ} (hd : 0 < d)
    (hr : (1 : ℝ)/2 ≤ Real.exp (-d)) (hab : a ≤ b) :
    |globalPoissonRadialDefect q s d (b : AddCircle (2*Real.pi))-
      globalPoissonRadialDefect q s d (a : AddCircle (2*Real.pi))| ≤
      24*‖q‖*(b-a)*d^((α : ℝ)-2) := by
  have hq : ‖globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)‖ ≤ ‖q‖*d^(α : ℝ) := by
    simpa only [show s-(s+d) = -d by ring,abs_neg,abs_of_pos hd] using!
      norm_globalSourceAngularSlice_sub_le q s (s+d)
  have hb := abs_exp_circlePoissonRadialValue_angle_sub_near_le hd hr hab
    (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d))
  calc
    _ ≤ ((24/d^2)*‖globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)‖)*(b-a) := hb
    _ ≤ ((24/d^2)*(‖q‖*d^(α : ℝ)))*(b-a) := by gcongr
    _ = _ := by rw [Real.rpow_sub hd,Real.rpow_two]; ring

theorem abs_globalPoissonRadialDefect_angle_sub_far_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {d a b : ℝ} (hd : 0 < d)
    (hr : Real.exp (-d) ≤ (1 : ℝ)/2) (hab : a ≤ b) :
    |globalPoissonRadialDefect q s d (b : AddCircle (2*Real.pi))-
      globalPoissonRadialDefect q s d (a : AddCircle (2*Real.pi))| ≤
      1360*‖q‖*(b-a)*Real.exp (-d) := by
  have hq : ‖globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)‖ ≤ 2*‖q‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_globalSourceAngularSlice_le q s)
      (norm_globalSourceAngularSlice_le q (s+d))).trans_eq (by ring))
  have hb := abs_exp_circlePoissonRadialValue_angle_sub_far_le hd hr hab
    (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d))
  calc
    _ ≤ (680*Real.exp (-d)*‖globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)‖)*(b-a) := hb
    _ ≤ (680*Real.exp (-d)*(2*‖q‖))*(b-a) := by gcongr
    _ = _ := by ring

theorem integral_abs_globalPoissonRadialDefect_angle_sub_near_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s a : ℝ) {h L : ℝ} (hh : 0 < h) (hL : h ≤ L)
    (hLlog : L ≤ Real.log 2) :
    (∫ d in h..L, |globalPoissonRadialDefect q s d ((a+h) : AddCircle (2*Real.pi))-
      globalPoissonRadialDefect q s d (a : AddCircle (2*Real.pi))|) ≤
      24*‖q‖*h^(α : ℝ)/(1-(α : ℝ)) := by
  have hi := (intervalIntegrable_globalPoissonRadialDefect_interval q s hh hL ((a+h) : AddCircle (2*Real.pi))).sub
    (intervalIntegrable_globalPoissonRadialDefect_interval q s hh hL (a : AddCircle (2*Real.pi)))
  have hpower : ContinuousOn (fun d : ℝ => d^((α : ℝ)-2)) (Icc h L) :=
    continuousOn_id.rpow_const (fun d hd => Or.inl (ne_of_gt (hh.trans_le hd.1)))
  have hp : IntervalIntegrable (fun d : ℝ => 24*‖q‖*h*d^((α : ℝ)-2)) volume h L :=
    (hpower.const_mul (24*‖q‖*h)).intervalIntegrable_of_Icc hL
  have hb : ∀ d ∈ Icc h L,
      |globalPoissonRadialDefect q s d ((a+h) : AddCircle (2*Real.pi))-
        globalPoissonRadialDefect q s d (a : AddCircle (2*Real.pi))| ≤
      24*‖q‖*h*d^((α : ℝ)-2) := by
    intro d hd
    have hr : (1 : ℝ)/2 ≤ Real.exp (-d) := by
      calc
        _ = Real.exp (-(Real.log 2)) := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hd.2])
    simpa only [show a+h-a=h by ring] using!
      abs_globalPoissonRadialDefect_angle_sub_near_le q s (hh.trans_le hd.1) hr (show a ≤ a+h by linarith)
  calc
    _ ≤ ∫ d in h..L, 24*‖q‖*h*d^((α : ℝ)-2) := intervalIntegral.integral_mono_on hL hi.abs hp hb
    _ = (24*‖q‖)*(h*(∫ d in h..L, d^((α : ℝ)-2))) := by rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ (24*‖q‖)*(h^(α : ℝ)/(1-(α : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_integral_shift_power_le hα1 hh hL) (by positivity)
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
