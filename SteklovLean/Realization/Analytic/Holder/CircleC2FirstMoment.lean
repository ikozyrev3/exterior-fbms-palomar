module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Coefficients

@[expose] public section

/-! # Absolute first frequency moment of actual C²,α data for α>0
The moment is derived from the Hölder second derivative, with an explicit
positive exponent. No coefficient summability is an input hypothesis.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Holder

theorem circleC2RealCoefficient_first_weight_bound {α : ℝ≥0} (hα : (α : ℝ) ≤ 1)
    (f : CircleC2Jet α) (sine : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * |circleC2RealCoefficient f sine n| ≤
      (Real.pi * ‖f‖) * (n : ℝ)^(-1 - (α : ℝ)) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd := circleSecondHolder_weighted_coefficient_decay f.val.1 f.val.2.1 f.val.2.2
    (circleC2Jet_first_hasDerivAt f) (circleC2Jet_second_hasDerivAt f) sine n (by omega)
  have hpi : Real.pi ^ (α : ℝ) ≤ Real.pi :=
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) hα).trans_eq (Real.rpow_one _)
  have hb : (n : ℝ)^(α : ℝ) * |circleC2RealCoefficient f sine n| ≤ (Real.pi * ‖f‖) / (n : ℝ)^2 :=
    hd.trans (div_le_div_of_nonneg_right
      ((mul_le_mul (circleC2Jet_second_norm_le f) hpi (by positivity) (norm_nonneg _)).trans_eq (mul_comm _ _)) (sq_nonneg _))
  have hrpos := Real.rpow_pos_of_pos hn0 (α : ℝ)
  have hc := (le_div_iff₀ (sq_pos_of_pos hn0)).mp hb
  have he : (n : ℝ)^(-1 - (α : ℝ)) * ((n : ℝ)^(α : ℝ) * (n : ℝ)^2) = (n : ℝ) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    convert! Real.rpow_one (n : ℝ) using 1; congr 1; ring
  have hpos : 0 < (n : ℝ)^(α : ℝ) * (n : ℝ)^2 := mul_pos hrpos (sq_pos_of_pos hn0)
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    _ = (n : ℝ) * (((n : ℝ)^(α : ℝ) * |circleC2RealCoefficient f sine n|) * (n : ℝ)^2) := by ring
    _ ≤ (n : ℝ) * (Real.pi * ‖f‖) := mul_le_mul_of_nonneg_left hc hn0.le
    _ = _ := by rw [mul_assoc, mul_assoc, he]; ring

theorem summable_circleC2RealCoefficient_first_moment {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα : (α : ℝ) ≤ 1) (f : CircleC2Jet α) (sine : Bool) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * |circleC2RealCoefficient f sine (k + 2)|) := by
  have hs := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr
    (show -1 - (α : ℝ) < -1 by linarith))
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun k => circleC2RealCoefficient_first_weight_bound hα f sine (k + 2) (by omega))
    (hs.mul_left (Real.pi * ‖f‖))

end Steklov.Realization.Analytic.Holder
