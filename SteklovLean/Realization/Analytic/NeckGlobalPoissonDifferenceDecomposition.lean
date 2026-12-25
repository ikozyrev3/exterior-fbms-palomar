module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonMixed
public import SteklovLean.Realization.Analytic.Holder.CircleLogPoissonPrimitive
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialLinear
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefectIntegral
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonKernelShiftIntegral

@[expose] public section

/-! Exact source-independent kernel cancellation in differences of the genuine defect. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_8469c74c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem globalPoissonRadialDefect_shift_decomposition {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {h d : ℝ} (hh : 0 ≤ h) (hd : 0 < d)
    (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialDefect q (s+h) d θ-globalPoissonRadialDefect q s (d+h) θ =
      -globalPoissonRadialKernelShift q (s+h) h d θ+
        Real.exp (-(d+h))*circlePoissonRadialValue (Real.exp (-(d+h)))
          (globalSourceAngularSlice q (s+h)-globalSourceAngularSlice q s) θ := by
  have he : s+h+d = s+(d+h) := by ring
  simp only [globalPoissonRadialDefect,globalPoissonRadialKernelShift,
    circlePoissonRadialValue_sub (Real.exp_pos (-d)) (Real.exp_lt_one_iff.mpr (by linarith : -d < 0)),
    circlePoissonRadialValue_sub (Real.exp_pos (-(d+h)))
      (Real.exp_lt_one_iff.mpr (by linarith : -(d+h) < 0)),he]
  ring

theorem intervalIntegrable_globalPoissonRadialDefect_interval {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (θ : AddCircle (2*Real.pi)) :
    IntervalIntegrable (fun d => globalPoissonRadialDefect q s d θ) volume a b :=
  ((continuousOn_globalPoissonRadialDefect_increment q s θ).mono
    (fun _ hd => ha.trans_le hd.1)).intervalIntegrable_of_Icc hab

theorem abs_integral_globalSourceIncrement_radial_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (θ : AddCircle (2*Real.pi)) :
    |∫ d in a..b, Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d))
      (globalSourceAngularSlice q t-globalSourceAngularSlice q s) θ| ≤ 2*‖q‖*|t-s|^(α : ℝ) := by
  exact (abs_integral_exp_circlePoissonRadialValue_le ha hab _ θ).trans
    ((mul_le_mul_of_nonneg_left (norm_globalSourceAngularSlice_sub_le q t s) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

theorem integral_globalPoissonRadialDefect_shift_decomposition {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {h b : ℝ} (hh : 0 < h) (hb : h ≤ b)
    (θ : AddCircle (2*Real.pi)) :
    (∫ d in h..b, globalPoissonRadialDefect q (s+h) d θ)-
        (∫ d in (h+h)..(b+h), globalPoissonRadialDefect q s d θ) =
      -(∫ d in h..b, globalPoissonRadialKernelShift q (s+h) h d θ)+
        (logarithmicPoissonValue (globalSourceAngularSlice q (s+h)-globalSourceAngularSlice q s) (h+h) θ-
          logarithmicPoissonValue (globalSourceAngularSlice q (s+h)-globalSourceAngularSlice q s) (b+h) θ) := by
  have hh2 : 0 < h+h := by linarith
  have hb2 : h+h ≤ b+h := by linarith
  have hD := intervalIntegrable_globalPoissonRadialDefect_interval q s hh2 hb2 θ
  have hDshift : IntervalIntegrable (fun d => globalPoissonRadialDefect q s (d+h) θ) volume h b := by
    simpa only [add_sub_cancel_right] using! hD.comp_add_right h
  have hK := intervalIntegrable_exp_circlePoissonRadialValue hh2 hb2
    (globalSourceAngularSlice q (s+h)-globalSourceAngularSlice q s) θ
  have hKshift : IntervalIntegrable (fun d => Real.exp (-(d+h))*circlePoissonRadialValue (Real.exp (-(d+h)))
      (globalSourceAngularSlice q (s+h)-globalSourceAngularSlice q s) θ) volume h b := by
    simpa only [add_sub_cancel_right] using! hK.comp_add_right h
  rw [← intervalIntegral.integral_comp_add_right (fun d => globalPoissonRadialDefect q s d θ) h,
    ← intervalIntegral.integral_sub (intervalIntegrable_globalPoissonRadialDefect_interval q (s+h) hh hb θ) hDshift]
  have he : EqOn (fun d => globalPoissonRadialDefect q (s+h) d θ-globalPoissonRadialDefect q s (d+h) θ)
      (fun d =>
        -globalPoissonRadialKernelShift q (s+h) h d θ+
          Real.exp (-(d+h))*circlePoissonRadialValue (Real.exp (-(d+h)))
            (globalSourceAngularSlice q (s+h)-globalSourceAngularSlice q s) θ) (uIcc h b) := by
    intro d hd
    rw [uIcc_of_le hb] at hd
    exact globalPoissonRadialDefect_shift_decomposition q s hh.le (hh.trans_le hd.1) θ
  rw [intervalIntegral.integral_congr he]
  have hsum := intervalIntegral.integral_add
    (intervalIntegrable_globalPoissonRadialKernelShift q (s+h) hh hb θ).neg hKshift
  simp only [Pi.neg_apply] at hsum
  rw [hsum,intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_add_right (fun d => Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d))
      (globalSourceAngularSlice q (s+h)-globalSourceAngularSlice q s) θ) h,
    integral_exp_circlePoissonRadialValue hh2 hb2]

end Steklov.Realization.Analytic.Neck
