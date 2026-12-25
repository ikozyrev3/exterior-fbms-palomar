module

public import SteklovLean.Realization.Analytic.Holder.CircleLogPoissonKernelShift
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonDefect

@[expose] public section

/-! Radial kernel shift against an actual source increment: the scale h*d^(alpha-2). -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_c1fab4a6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_globalPoissonRadialKernelShift_le {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {d h : ℝ} (hd : 0 < d) (hh : 0 ≤ h)
    (hdh : d+h ≤ 1) (hr : (1 : ℝ)/2 ≤ Real.exp (-(d+h))) (θ : AddCircle (2*Real.pi)) :
    |Real.exp (-(d+h))*circlePoissonRadialValue (Real.exp (-(d+h)))
        (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)) θ-
      Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d))
        (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)) θ| ≤
      24*‖q‖*h*d^((α : ℝ)-2) := by
  have hq : ‖globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)‖ ≤ ‖q‖*d^(α : ℝ) := by
    simpa only [show s-(s+d) = -d by ring,abs_neg,abs_of_pos hd] using!
      norm_globalSourceAngularSlice_sub_le q s (s+d)
  have hb := abs_exp_circlePoissonRadialValue_sub_le hd (show d ≤ d+h by linarith) hdh hr
    (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)) θ
  rw [show d+h-d = h by ring] at hb
  calc
    _ ≤ ((24/d^2)*‖globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)‖)*h := hb
    _ ≤ ((24/d^2)*(‖q‖*d^(α : ℝ)))*h := by gcongr
    _ = 24*‖q‖*h*d^((α : ℝ)-2) := by
      rw [Real.rpow_sub hd,Real.rpow_two]
      ring

end Steklov.Realization.Analytic.Neck
