module

public import SteklovLean.Realization.Analytic.NeckGlobalPoissonNearScalar
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonShiftedIntervalHolder

@[expose] public section

/-! Same-upper-limit radial Holder estimate for the actual singular near integral. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_f1bc34dd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonNearRadialConstant (α : ℝ≥0) (L : ℝ) : ℝ :=
  4/(α : ℝ)+4*2^(α : ℝ)/(α : ℝ)+24/(1-(α : ℝ))+2+4*(L/2)^((α : ℝ)-1)

theorem abs_integral_globalPoissonRadialDefect_top_strip_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) {L h : ℝ} (_hL : 0 < L) (hLlog : L ≤ Real.log 2)
    (hh : 0 < h) (hhL : h ≤ L/3) (θ : AddCircle (2*Real.pi)) :
    |∫ d in (L-h)..L, globalPoissonRadialDefect q s d θ| ≤
      (4*(L/2)^((α : ℝ)-1))*‖q‖*h := by
  have hm : 0 < L/2 := by linarith
  have hab : L-h ≤ L := by linarith
  have hc : ∀ d ∈ uIoc (L-h) L, ‖globalPoissonRadialDefect q s d θ‖ ≤
      4*‖q‖*(L/2)^((α : ℝ)-1) := by
    intro d hd
    rw [uIoc_of_le hab] at hd
    have hd0 : 0 < d := by linarith [hd.1]
    have hr : (1 : ℝ)/2 ≤ Real.exp (-d) := by
      calc
        _ = Real.exp (-(Real.log 2)) := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hd.2])
    exact (abs_globalPoissonRadialDefect_near_le q s hd0 hr θ).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm (by linarith [hd.1]) (by linarith)) (by positivity))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hc
  rw [Real.norm_eq_abs,show L-(L-h)=h by ring,abs_of_pos hh] at hb
  exact hb.trans_eq (by ring)

theorem abs_integral_globalPoissonRadialDefect_near_sub_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α) (s : ℝ)
    {L h : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hLlog : L ≤ Real.log 2)
    (hh : 0 < h) (hhL : h ≤ L/3) (θ : AddCircle (2*Real.pi)) :
    |(∫ d in 0..L, globalPoissonRadialDefect q (s+h) d θ)-
        (∫ d in 0..L, globalPoissonRadialDefect q s d θ)| ≤
      globalPoissonNearRadialConstant α L*‖q‖*h^(α : ℝ) := by
  have h2 : 0 < h+h := by linarith
  have h2L : h+h ≤ L := by linarith
  have hb : h ≤ L-h := by linarith
  have hb0 : 0 < L-h := by linarith
  have hI := integral_globalPoissonRadialDefect_near_split hα0 q (s+h) hh hb θ
  have hJ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_globalPoissonRadialDefect_near hα0 q (s+h) (show 0 ≤ h by linarith) θ)
    (intervalIntegrable_globalPoissonRadialDefect_interval q (s+h) hh (show h ≤ L by linarith) θ)
  have hT := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_globalPoissonRadialDefect_interval q (s+h) hh hb θ)
    (intervalIntegrable_globalPoissonRadialDefect_interval q (s+h) hb0 (show L-h ≤ L by linarith) θ)
  have hS := integral_globalPoissonRadialDefect_near_split hα0 q s h2 h2L θ
  have hdecomp : (∫ d in 0..L, globalPoissonRadialDefect q (s+h) d θ)-
      (∫ d in 0..L, globalPoissonRadialDefect q s d θ) =
      (∫ d in 0..h, globalPoissonRadialDefect q (s+h) d θ)-
      (∫ d in 0..(h+h), globalPoissonRadialDefect q s d θ)+
      ((∫ d in h..(L-h), globalPoissonRadialDefect q (s+h) d θ)-
        (∫ d in (h+h)..L, globalPoissonRadialDefect q s d θ))+
      (∫ d in (L-h)..L, globalPoissonRadialDefect q (s+h) d θ) := by
    linarith
  have hnear := abs_integral_globalPoissonRadialDefect_near_le hα0 q (s+h) hh.le
    (show h ≤ Real.log 2 by linarith) θ
  have hnear2 := abs_integral_globalPoissonRadialDefect_near_le hα0 q s h2.le
    (h2L.trans hLlog) θ
  have hpow2 : (h+h)^(α : ℝ) = 2^(α : ℝ)*h^(α : ℝ) := by
    rw [show h+h=2*h by ring,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hh.le]
  rw [hpow2] at hnear2
  have hr : (1 : ℝ)/2 ≤ Real.exp (-((L-h)+h)) := by
    rw [sub_add_cancel]
    calc
      _ = Real.exp (-(Real.log 2)) := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hLlog)
  have hmiddle := abs_integral_globalPoissonRadialDefect_shift_sub_le hα1 q s hh hb
    (show (L-h)+h ≤ 1 by linarith) hr θ
  rw [sub_add_cancel] at hmiddle
  have htop := abs_integral_globalPoissonRadialDefect_top_strip_le hα1 q (s+h) hL hLlog hh hhL θ
  have hhpow : h ≤ h^(α : ℝ) := Real.self_le_rpow_of_le_one hh.le (by linarith) hα1.le
  have htop' : |∫ d in (L-h)..L, globalPoissonRadialDefect q (s+h) d θ| ≤
      (4*(L/2)^((α : ℝ)-1))*‖q‖*h^(α : ℝ) :=
    htop.trans (mul_le_mul_of_nonneg_left hhpow (by positivity))
  rw [hdecomp]
  apply le_trans ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  calc
    _ ≤ 4*‖q‖*h^(α : ℝ)/(α : ℝ)+4*‖q‖*(2^(α : ℝ)*h^(α : ℝ))/(α : ℝ)+
        (24/(1-(α : ℝ))+2)*‖q‖*h^(α : ℝ)+(4*(L/2)^((α : ℝ)-1))*‖q‖*h^(α : ℝ) :=
      add_le_add (add_le_add ((abs_sub _ _).trans (add_le_add hnear hnear2)) hmiddle) htop'
    _ = globalPoissonNearRadialConstant α L*‖q‖*h^(α : ℝ) := by
      unfold globalPoissonNearRadialConstant
      ring

end Steklov.Realization.Analytic.Neck
