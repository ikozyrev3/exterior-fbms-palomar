module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonOperator
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonSmallShift

@[expose] public section

/-! # Uniform no-loss Hölder estimates for every real angular shift -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_17feea06_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def conjugateHolderSeminormConstant (α : ℝ≥0) : ℝ :=
  conjugateHolderSmallConstant α + 2 * conjugateHolderSupConstant α * (4 : ℝ) ^ (α : ℝ)

theorem conjugateHolderSeminormConstant_nonneg {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    0 ≤ conjugateHolderSeminormConstant α := by
  exact add_nonneg (conjugateHolderSmallConstant_nonneg hα0 hα1)
    (mul_nonneg (mul_nonneg (by norm_num) (conjugateHolderSupConstant_nonneg hα0)) (by positivity))

theorem conjugatePoisson_real_shift_holder {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α)
    (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (hr1 : p.1.val < 1) (h : ℝ) :
    |circleConjugatePoissonClosed hα0 q (p.1, p.2-(h : AddCircle (2 * Real.pi))) -
      circleConjugatePoissonClosed hα0 q p| ≤
      conjugateHolderSeminormConstant α * ‖q‖ * |h| ^ (α : ℝ) := by
  by_cases hh0 : h = 0
  · subst h
    simp only [AddCircle.coe_zero, sub_zero, sub_self, abs_zero, Real.zero_rpow hα0.ne', mul_zero, le_refl]
  · by_cases hh : |h| ≤ (1/4 : ℝ)
    · have hC : conjugateHolderSmallConstant α ≤ conjugateHolderSeminormConstant α := by
        unfold conjugateHolderSeminormConstant
        exact le_add_of_nonneg_right (by have hB := conjugateHolderSupConstant_nonneg hα0; positivity)
      exact (conjugatePoisson_small_shift_holder hα0 hα1 q p hr1 hh0 hh).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg q)) (by positivity))
    · have hhbig : (1/4 : ℝ) < |h| := lt_of_not_ge hh
      have h1 : 1 ≤ (4 : ℝ)*|h| := by linarith
      have hp := Real.one_le_rpow h1 hα0.le
      rw [Real.mul_rpow (show (0 : ℝ) ≤ 4 by norm_num) (abs_nonneg h)] at hp
      have hB := conjugateHolderSupConstant_nonneg hα0
      have hC : 2 * conjugateHolderSupConstant α * (4 : ℝ) ^ (α : ℝ) ≤ conjugateHolderSeminormConstant α := by
        unfold conjugateHolderSeminormConstant
        exact le_add_of_nonneg_left (conjugateHolderSmallConstant_nonneg hα0 hα1)
      calc
        _ ≤ conjugateHolderSupConstant α * ‖q‖ + conjugateHolderSupConstant α * ‖q‖ :=
          (abs_sub _ _).trans (add_le_add (abs_circleConjugatePoissonClosed_le hα0 q _)
            (abs_circleConjugatePoissonClosed_le hα0 q p))
        _ = (2 * conjugateHolderSupConstant α * ‖q‖) * 1 := by ring
        _ ≤ (2 * conjugateHolderSupConstant α * ‖q‖) * ((4 : ℝ) ^ (α : ℝ) * |h| ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = (2 * conjugateHolderSupConstant α * (4 : ℝ) ^ (α : ℝ)) * ‖q‖ * |h| ^ (α : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg q)) (by positivity)

end Steklov.Realization.Analytic.Holder
