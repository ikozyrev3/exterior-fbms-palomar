module

public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.Holder.QuotientHolderBound
public import SteklovLean.Realization.Analytic.VerticalPeriodizationStrip

@[expose] public section

/-! Uniform Holder control on the actual complex coordinate cover. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder

theorem verticalPeriodization_strip_holder {L : ℝ} (hL : 3≤L) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (z w : ℂ) (hz0 : -1≤z.im) (hz1 : z.im≤L+1)
    (hw0 : -1≤w.im) (hw1 : w.im≤L+1) :
    |verticalPeriodization L (values q) z-verticalPeriodization L (values q) w|
      ≤ (4*‖quotient q‖)*dist z w^(α : ℝ) := by
  rw [verticalPeriodization_strip_sum hL _ hq z hz0 hz1,
    verticalPeriodization_strip_sum hL _ hq w hw0 hw1, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n∈Finset.Icc (-2:ℤ) 1,
        |values q (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)-
          values q (w+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n∈Finset.Icc (-2:ℤ) 1, ‖quotient q‖*dist z w^(α : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      simpa only [dist_add_right] using abs_values_sub_le_quotient_norm q
        (z+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
        (w+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
    _ = _ := by norm_num [Finset.sum_const, Int.toNat]; ring

theorem verticalPeriodization_near_holder {L : ℝ} (hL : 3≤L) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (z w : ℂ) (hzw : dist z w≤1) :
    |verticalPeriodization L (values q) z-verticalPeriodization L (values q) w|
      ≤ (4*‖quotient q‖)*dist z w^(α : ℝ) := by
  obtain ⟨n,hn0,hn1⟩ := exists_vertical_fundamental_strip_shift (by linarith : 0<L) z
  let c : ℂ := (((n : ℝ)*L : ℝ) : ℂ)*Complex.I
  have ha : |(w+c).im-(z+c).im|≤1 := by
    have h := Complex.abs_im_le_norm (w-z)
    simpa only [Complex.sub_im, Complex.add_im, add_sub_add_right_eq_sub,
      ← dist_eq_norm, dist_comm] using h.trans (by simpa only [← dist_eq_norm, dist_comm] using hzw)
  change 0≤(z+c).im at hn0
  change (z+c).im≤L at hn1
  have hw0 : -1≤(w+c).im := by have := le_abs_self ((z+c).im-(w+c).im); rw [abs_sub_comm] at this; dsimp [c] at *; linarith
  have hw1 : (w+c).im≤L+1 := by have := le_abs_self ((w+c).im-(z+c).im); dsimp [c] at *; linarith
  have h := verticalPeriodization_strip_holder hL q hq (z+c) (w+c)
    (by linarith) (by linarith) hw0 hw1
  simpa only [c, verticalPeriodization_int_shift, dist_add_right] using h

theorem verticalPeriodization_holder {L : ℝ} (hL : 3≤L) {α : ℝ≥0}
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0) (z w : ℂ) :
    |verticalPeriodization L (values q) z-verticalPeriodization L (values q) w|
      ≤ max (4*‖quotient q‖) (8*‖values q‖)*dist z w^(α : ℝ) := by
  by_cases hzw : dist z w≤1
  · exact (verticalPeriodization_near_holder hL q hq z w hzw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (dist_nonneg) _))
  · have hd : 1≤dist z w := le_of_lt (lt_of_not_ge hzw)
    have hv (x : ℂ) : |verticalPeriodization L (values q) x|≤4*‖values q‖ :=
      abs_verticalPeriodization_le hL _ hq (fun y ↦ (values q).norm_coe_le_norm y) x
    calc
      _ ≤ |verticalPeriodization L (values q) z|+|verticalPeriodization L (values q) w| := abs_sub _ _
      _ ≤ 8*‖values q‖ := by linarith [hv z,hv w]
      _ ≤ (8*‖values q‖)*dist z w^(α : ℝ) :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd α.property)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


end Steklov.Realization.Analytic
