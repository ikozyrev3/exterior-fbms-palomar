module

public import Mathlib
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.Holder.QuotientHolderBound

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! For lem:sheet: sources on the sheet with half holes, of size `M/r²` near the holes and with the weight `e^{δt}` at the
end. A part vanishing near the holes is a source on the filled sheet. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_5ab42db3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem abs_sqrt_sub_sqrt_le (x y x' y' : ℝ) : |√(x ^ 2 + y ^ 2) - √(x' ^ 2 + y' ^ 2)| ≤ |x - x'| + |y - y'| := by
  have e (x y : ℝ) : √(x ^ 2 + y ^ 2) = ‖(⟨x, y⟩ : ℂ)‖ := by rw [Complex.norm_eq_sqrt_sq_add_sq]
  rw [e, e]
  exact (abs_norm_sub_norm_le _ _).trans (Complex.norm_le_abs_re_add_abs_im _)


section
variable {ι : Type*} {a δ Sh M : ℝ} {α : ℝ≥0} {c : ι → ℝ} {G : FilledCylinder a → ℝ}


end

/-- A bounded function with a Hölder bound at small distances is a source. -/
theorem exists_source_of_local {X : Type*} [MetricSpace X] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {f : X → ℝ}
    {A H s : ℝ} (hs : 0 < s) (hA : ∀ x, |f x| ≤ A) (hH : 0 ≤ H)
    (h : ∀ x y, dist x y ≤ s / 4 → |f x - f y| ≤ H * (dist x y / s) ^ (α : ℝ)) :
    ∃ F : Source X α, (∀ x, values F x = f x) ∧ ‖values F‖ ≤ max A 0 ∧ ‖quotient F‖ ≤ (H + 8 * max A 0) / s ^ (α : ℝ) := by
  have hA0 : 0 ≤ max A 0 := le_max_right _ _
  have hsα : 0 < s ^ (α : ℝ) := Real.rpow_pos_of_pos hs _
  have hglob (x y : X) : |f x - f y| ≤ (H + 8 * max A 0) / s ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
    have e : (H + 8 * max A 0) / s ^ (α : ℝ) * dist x y ^ (α : ℝ) = (H + 8 * max A 0) * (dist x y / s) ^ (α : ℝ) := by
      rw [Real.div_rpow dist_nonneg hs.le]
      ring
    rw [e]
    have hr : 0 ≤ (dist x y / s) ^ (α : ℝ) := Real.rpow_nonneg (by positivity) _
    rcases le_or_gt (dist x y) (s / 4) with hd | hd
    · exact (h x y hd).trans (mul_le_mul_of_nonneg_right (by linarith) hr)
    · have h1 : |f x - f y| ≤ 2 * max A 0 := by
        have := abs_sub (f x) (f y)
        have := hA x
        have := hA y
        have := le_max_left A 0
        linarith
      have h2 : 1 / 4 ≤ (dist x y / s) ^ (α : ℝ) := by
        have h3 : (1 / 4 : ℝ) ≤ dist x y / s := (le_div_iff₀ hs).mpr (by linarith)
        exact (Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) hα1).trans
          (Real.rpow_le_rpow (by norm_num) h3 hα.le)
      have h4 := mul_le_mul_of_nonneg_left h2 hA0
      have h5 := mul_nonneg hH hr
      nlinarith
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun y => (H + 8 * max A 0) / s ^ (α : ℝ) * dist y x ^ (α : ℝ)) (𝓝 x) (𝓝 0) := by
      have h0 : ContinuousAt (fun y => (H + 8 * max A 0) / s ^ (α : ℝ) * dist y x ^ (α : ℝ)) x :=
        continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hα.le))
      have h1 := h0.tendsto
      simpa [Real.zero_rpow hα.ne'] using h1
    exact squeeze_zero (fun y => dist_nonneg) (fun y => hglob y x) hlim
  let F := ofBounded (BoundedContinuousFunction.ofNormedAddCommGroup f hcont (max A 0) fun x => (hA x).trans (le_max_left _ _))
    _ hglob
  refine ⟨F, fun x => rfl, BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hcont hA0
    fun x => (hA x).trans (le_max_left _ _), ?_⟩
  exact norm_quotient_le_of_holder_bound F (by positivity) hglob

end Steklov.Realization.Analytic
