module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadialJoint
public import SteklovLean.Realization.Analytic.Holder.KernelShiftPowerIntegral
public import SteklovLean.Realization.Analytic.NeckGlobalMomentFlatGreen
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonKernelShift

@[expose] public section

/-! Integration of the actual source-increment kernel shift, with no logarithmic loss. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_e08e72b4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalPoissonRadialKernelShift {α : ℝ≥0} (q : Source GlobalAngularCylinder α)
    (s h d : ℝ) (θ : AddCircle (2*Real.pi)) : ℝ :=
  Real.exp (-(d+h))*circlePoissonRadialValue (Real.exp (-(d+h)))
      (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)) θ-
    Real.exp (-d)*circlePoissonRadialValue (Real.exp (-d))
      (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d)) θ

theorem continuousOn_globalPoissonRadialKernelShift {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle (2*Real.pi)) :
    ContinuousOn (fun d => globalPoissonRadialKernelShift q s h d θ) (Ioi (0 : ℝ)) := by
  let : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.isLocallyClosed.locallyCompactSpace
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun d : Ioi (0 : ℝ) =>
      globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d.val)) :=
    continuous_const.sub ((continuous_globalSourceAngularSlice α q).comp (by fun_prop))
  have hf (k : ℝ) (hk : 0 ≤ k) : Continuous (fun d : Ioi (0 : ℝ) =>
      Real.exp (-(d.val+k))*circlePoissonRadialValue (Real.exp (-(d.val+k)))
        (globalSourceAngularSlice q s-globalSourceAngularSlice q (s+d.val)) θ) := by
    let r (d : Ioi (0 : ℝ)) : Ioo (0 : ℝ) 1 :=
      ⟨Real.exp (-(d.val+k)),Real.exp_pos _,Real.exp_lt_one_iff.mpr (by have hd : 0 < d.val := d.property; linarith)⟩
    have hr : Continuous r := by unfold r; fun_prop
    have hv := continuous_circlePoissonRadialValue_parametric r _ (fun _ => θ) hr hc continuous_const
    have he : Continuous (fun d : Ioi (0 : ℝ) => Real.exp (-(d.val+k))) := by fun_prop
    simpa only [r,Function.comp_def] using! he.mul hv
  simpa only [globalPoissonRadialKernelShift,add_zero] using! (hf h hh).sub (hf 0 le_rfl)

theorem intervalIntegrable_globalPoissonRadialKernelShift {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (s : ℝ) {h b : ℝ} (hh : 0 < h) (hb : h ≤ b)
    (θ : AddCircle (2*Real.pi)) :
    IntervalIntegrable (fun d => globalPoissonRadialKernelShift q s h d θ) MeasureTheory.volume h b :=
  ((continuousOn_globalPoissonRadialKernelShift q s hh.le θ).mono
    (fun _ hd => hh.trans_le hd.1)).intervalIntegrable_of_Icc hb

theorem integral_abs_globalPoissonRadialKernelShift_le {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source GlobalAngularCylinder α) (s : ℝ) {h b : ℝ} (hh : 0 < h) (hb : h ≤ b)
    (hb1 : b+h ≤ 1) (hr : (1 : ℝ)/2 ≤ Real.exp (-(b+h))) (θ : AddCircle (2*Real.pi)) :
    (∫ d in h..b, |globalPoissonRadialKernelShift q s h d θ|) ≤
      24*‖q‖*h^(α : ℝ)/(1-(α : ℝ)) := by
  have hi := intervalIntegrable_globalPoissonRadialKernelShift q s hh hb θ
  have hpower : ContinuousOn (fun d : ℝ => d^((α : ℝ)-2)) (Icc h b) :=
    continuousOn_id.rpow_const (fun d hd => Or.inl (ne_of_gt (hh.trans_le hd.1)))
  have hp : IntervalIntegrable (fun d : ℝ => 24*‖q‖*h*d^((α : ℝ)-2)) MeasureTheory.volume h b :=
    (hpower.const_mul (24*‖q‖*h)).intervalIntegrable_of_Icc hb
  have hbound : ∀ d ∈ Icc h b, |globalPoissonRadialKernelShift q s h d θ| ≤
      24*‖q‖*h*d^((α : ℝ)-2) := by
    intro d hd
    have hrd : (1 : ℝ)/2 ≤ Real.exp (-(d+h)) :=
      hr.trans (Real.exp_le_exp.mpr (by linarith [hd.2]))
    exact abs_globalPoissonRadialKernelShift_le q s (hh.trans_le hd.1) hh.le
      (by linarith [hd.2]) hrd θ
  calc
    _ ≤ ∫ d in h..b, 24*‖q‖*h*d^((α : ℝ)-2) :=
      intervalIntegral.integral_mono_on hb hi.abs hp hbound
    _ = (24*‖q‖)*(h*(∫ d in h..b, d^((α : ℝ)-2))) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    _ ≤ (24*‖q‖)*(h^(α : ℝ)/(1-(α : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_integral_shift_power_le hα1 hh hb) (by positivity)
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
