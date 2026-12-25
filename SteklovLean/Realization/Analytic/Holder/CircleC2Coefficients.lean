module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.Holder.CircleC2Jet
public import SteklovLean.Realization.Analytic.Holder.CircleParametricDerivative
public import SteklovLean.Realization.Analytic.Holder.CircleSecondHolderDecay

@[expose] public section

/-! # Quadratic coefficient control from actual complete circle C²,α data -/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

def circleC2RealCoefficient {α : ℝ≥0} (f : CircleC2Jet α) (sine : Bool) (n : ℕ) : ℝ :=
  2 * angularMoment (2 * Real.pi) f.val.1 sine (n : ℤ)

theorem circleC2RealCoefficient_quadratic_bound {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (sine : Bool) (n : ℕ) (hn : 1 ≤ n) :
    |circleC2RealCoefficient f sine n| ≤ Real.pi * ‖f‖ / (n : ℝ) ^ 2 := by
  have hnp : 1 ≤ (n : ℝ) ^ (α : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) α.coe_nonneg
  have hp : Real.pi ^ (α : ℝ) ≤ Real.pi := by
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hpi hα
  have hd := circleSecondHolder_weighted_coefficient_decay f.val.1 f.val.2.1 f.val.2.2
    (circleC2Jet_first_hasDerivAt f) (circleC2Jet_second_hasDerivAt f) sine n (by omega)
  calc
    _ ≤ (n : ℝ) ^ (α : ℝ) * |circleC2RealCoefficient f sine n| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hnp (abs_nonneg (circleC2RealCoefficient f sine n))
    _ ≤ (‖f.val.2.2‖ * Real.pi ^ (α : ℝ)) / (n : ℝ) ^ 2 := hd
    _ ≤ (‖f‖ * Real.pi) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul (circleC2Jet_second_norm_le f) hp (by positivity) (norm_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem circleC2RealCoefficient_coarse_bound {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (sine : Bool) (n : ℕ) (hn : 1 ≤ n) :
    |circleC2RealCoefficient f sine n| ≤ Real.pi * ‖f‖ := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < (n : ℝ) ^ 2 := by nlinarith
  apply (circleC2RealCoefficient_quadratic_bound hα f sine n hn).trans
  apply (div_le_iff₀ hpos).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hn2 (mul_nonneg Real.pi_pos.le (norm_nonneg f))

end Steklov.Realization.Analytic.Holder
