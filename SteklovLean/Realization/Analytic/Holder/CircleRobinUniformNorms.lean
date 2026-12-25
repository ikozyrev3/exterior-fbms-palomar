module

public import SteklovLean.Realization.Analytic.Holder.CircleRobinNorms

@[expose] public section

/-! Uniform Robin smoothing constant for all coefficients with |c|<=1. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder

theorem circleRobinC2Constant_nonneg (α : ℝ≥0) (c : ℝ) : 0≤circleRobinC2Constant α c :=
  (circleRobinSeriesConstant_nonneg α).trans (le_max_left _ _)

theorem circleRobinC2Constant_le_one (α : ℝ≥0) {c : ℝ} (hc : |c|≤1) :
    circleRobinC2Constant α c≤circleRobinC2Constant α 1 := by
  have hc2 : |c^2|≤1 := by
    rw [abs_pow]
    nlinarith only [hc,abs_nonneg c]
  have hfac : 0≤max 1 (Real.pi^(1-(α : ℝ)))*circleRobinSeriesConstant α :=
    mul_nonneg (by positivity) (circleRobinSeriesConstant_nonneg α)
  have hm := mul_le_mul_of_nonneg_right hc2 hfac
  unfold circleRobinC2Constant
  simp only [one_pow,abs_one,one_mul]
  apply max_le_max le_rfl
  nlinarith only [hc,hm]

end Steklov.Realization.Analytic.Holder
