module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonCutoffEstimate

@[expose] public section

/-! # No-loss Hölder control for small real shifts of the actual operator -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_a176c4c9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def conjugateHolderSmallConstant (α : ℝ≥0) : ℝ :=
  ((Real.pi+1) ^ (α : ℝ) + Real.pi ^ (α : ℝ)) / (α : ℝ) +
    24 * Real.pi ^ (α : ℝ) / (1-(α : ℝ)) + 1 / (Real.pi-1)

theorem conjugateHolderSmallConstant_nonneg {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    0 ≤ conjugateHolderSmallConstant α := by
  have hπ : 0 < Real.pi-1 := by linarith [Real.pi_gt_three]
  have hA : 0 < 1-(α : ℝ) := sub_pos.mpr hα1
  unfold conjugateHolderSmallConstant
  positivity

theorem cutoff_scaled_identity {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (N : ℝ) {t : ℝ} (ht : 0 < t) :
    N * (((Real.pi*t+t) ^ (α : ℝ) / (α : ℝ)) + ((Real.pi*t) ^ (α : ℝ) / (α : ℝ))) +
      (24 * Real.pi * N * t) * ((Real.pi*t) ^ ((α : ℝ)-1) / (1-(α : ℝ))) +
      (t / (Real.pi*t-t)) * (N * t ^ (α : ℝ)) =
        conjugateHolderSmallConstant α * N * t ^ (α : ℝ) := by
  have hπ : 0 < Real.pi-1 := by linarith [Real.pi_gt_three]
  have hden : Real.pi*t-t ≠ 0 := by
    have h := mul_pos hπ ht
    nlinarith
  rw [show Real.pi*t+t = (Real.pi+1)*t by ring]
  simp_rw [Real.mul_rpow Real.pi_pos.le ht.le,
    Real.mul_rpow (show 0 ≤ Real.pi+1 by positivity) ht.le]
  rw [Real.rpow_sub_one Real.pi_ne_zero (α : ℝ), Real.rpow_sub_one ht.ne' (α : ℝ)]
  unfold conjugateHolderSmallConstant
  field_simp [hα0.ne', (sub_pos.mpr hα1).ne', hπ.ne', ht.ne', Real.pi_ne_zero, hden]

theorem conjugatePoisson_small_shift_holder {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α)
    (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (hr1 : p.1.val < 1)
    {h : ℝ} (hh0 : h ≠ 0) (hh : |h| ≤ (1/4 : ℝ)) :
    |circleConjugatePoissonClosed hα0 q (p.1, p.2-(h : AddCircle (2 * Real.pi))) -
      circleConjugatePoissonClosed hα0 q p| ≤
      conjugateHolderSmallConstant α * ‖q‖ * |h| ^ (α : ℝ) := by
  have ht : 0 < |h| := abs_pos.mpr hh0
  have hsep : |h| < Real.pi*|h| := by
    have hp : 1 < Real.pi := by linarith [Real.pi_gt_three]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hp ht
  have hπ : Real.pi*|h|+|h| ≤ Real.pi := by
    have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ Real.pi+1 by positivity)
    nlinarith [Real.pi_gt_three]
  have hsmall : |h| ≤ (Real.pi*|h|) / Real.pi := by
    rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]
  exact (conjugatePoisson_difference_cutoff_bound hα0 hα1 q p hr1 hsep hπ hsmall).trans_eq
    (cutoff_scaled_identity hα0 hα1 ‖q‖ ht)

end Steklov.Realization.Analytic.Holder
