module

public import SteklovLean.Realization.Analytic.NeckGlobalMixedNearFar

@[expose] public section

/-! The actual mixed near integral satisfies the original angular Holder exponent. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_66e9d571_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_globalPoissonMixedNearIntegral_angle_sub_le {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : Source GlobalAngularCylinder α) (s a : ℝ)
    {h L : ℝ} (hh : 0 < h) (hL : h ≤ L) (hLlog : L ≤ Real.log 2) :
    |globalPoissonMixedNearIntegral q L s ((a+h) : AddCircle (2*Real.pi))-
      globalPoissonMixedNearIntegral q L s (a : AddCircle (2*Real.pi))| ≤
      (4/(α : ℝ)+24/(1-(α : ℝ)))*‖q‖*h^(α : ℝ) := by
  have hL0 : 0 ≤ L := hh.le.trans hL
  rw [globalPoissonMixedNearIntegral_split hα0 q s hh hL ((a+h) : AddCircle (2*Real.pi)),
    globalPoissonMixedNearIntegral_split hα0 q s hh hL (a : AddCircle (2*Real.pi))]
  have hb := abs_globalPoissonMixedNearIntegral_le hα0 q s hh.le (hL.trans hLlog) ((a+h) : AddCircle (2*Real.pi))
  have ha := abs_globalPoissonMixedNearIntegral_le hα0 q s hh.le (hL.trans hLlog) (a : AddCircle (2*Real.pi))
  have hm : |(∫ d in h..L, globalPoissonMixedDefect q s d ((a+h) : AddCircle (2*Real.pi)))-
      (∫ d in h..L, globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi)))| ≤
      24*‖q‖*h^(α : ℝ)/(1-(α : ℝ)) := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_globalPoissonMixedDefect_interval q s hh hL ((a+h) : AddCircle (2*Real.pi)))
      (intervalIntegrable_globalPoissonMixedDefect_interval q s hh hL (a : AddCircle (2*Real.pi)))]
    exact (intervalIntegral.abs_integral_le_integral_abs hL).trans
      (integral_abs_globalPoissonMixedDefect_angle_sub_near_le hα1 q s a hh hL hLlog)
  unfold globalPoissonMixedNearIntegral at *
  have he : (∫ d in 0..h, globalPoissonMixedDefect q s d ((a+h) : AddCircle (2*Real.pi)))+
      (∫ d in h..L, globalPoissonMixedDefect q s d ((a+h) : AddCircle (2*Real.pi)))-
      ((∫ d in 0..h, globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi)))+
        (∫ d in h..L, globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi)))) =
      ((∫ d in 0..h, globalPoissonMixedDefect q s d ((a+h) : AddCircle (2*Real.pi)))-
        (∫ d in 0..h, globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi))))+
      ((∫ d in h..L, globalPoissonMixedDefect q s d ((a+h) : AddCircle (2*Real.pi)))-
        (∫ d in h..L, globalPoissonMixedDefect q s d (a : AddCircle (2*Real.pi)))) := by ring
  rw [he]
  apply le_trans (abs_add_le _ _)
  calc
    _ ≤ (2*‖q‖*h^(α : ℝ)/(α : ℝ)+2*‖q‖*h^(α : ℝ)/(α : ℝ))+
        24*‖q‖*h^(α : ℝ)/(1-(α : ℝ)) := add_le_add ((abs_sub _ _).trans (add_le_add hb ha)) hm
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
