module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialLinear
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefect

@[expose] public section

/-! Quantitative radial differences of the genuine defect integrand. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_0682303a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_globalSourceRadialIncrement_sub_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s t d : ℝ) :
    ‖(globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d))-
      (globalSourceAngularSlice q t-globalSourceAngularSlice q (t+d))‖ ≤
      2*‖q‖*|s-t|^(α : ℝ) := by
  have he : (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d))-
      (globalSourceAngularSlice q t-globalSourceAngularSlice q (t+d)) =
      (globalSourceAngularSlice q s-globalSourceAngularSlice q t)-
      (globalSourceAngularSlice q (s+d)-globalSourceAngularSlice q (t+d)) := by abel
  rw [he]
  have h := norm_globalSourceAngularSlice_sub_le q (s+d) (t+d)
  rw [show s+d-(t+d)=s-t by ring] at h
  exact (norm_sub_le _ _).trans ((add_le_add (norm_globalSourceAngularSlice_sub_le q s t) h).trans_eq (by ring))

theorem globalPoissonRadialDefect_sub {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s t : ℝ) {d : ℝ} (hd : 0 < d) (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialDefect q s d θ-globalPoissonRadialDefect q t d θ =
      Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d))
        ((globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d))-
          (globalSourceAngularSlice q t-globalSourceAngularSlice q (t+d))) θ := by
  rw [circlePoissonRadialValue_sub (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))]
  unfold globalPoissonRadialDefect
  ring


theorem abs_globalPoissonRadialDefect_sub_far_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s t : ℝ) {d : ℝ} (hd : 0 < d)
    (hr : Real.exp (-d) ≤ (1 : ℝ)/2) (θ : AddCircle (2*Real.pi)) :
    |globalPoissonRadialDefect q s d θ-globalPoissonRadialDefect q t d θ| ≤
      160*‖q‖*|s-t|^(α : ℝ)*Real.exp (-d) := by
  rw [globalPoissonRadialDefect_sub q s t hd,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h := abs_circlePoissonRadialValue_le_small_radius (Real.exp_pos _).le hr
    ((globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d))-
      (globalSourceAngularSlice q t-globalSourceAngularSlice q (t+d))) θ
  exact ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (norm_globalSourceRadialIncrement_sub_le q s t d) (by norm_num : (0 : ℝ) ≤ 80))
      (Real.exp_pos _).le)).trans_eq (by ring)


end Steklov.Realization.Analytic.Neck
