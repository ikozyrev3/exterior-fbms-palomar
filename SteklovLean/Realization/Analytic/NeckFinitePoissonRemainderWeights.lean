module

public import SteklovLean.Realization.Analytic.NeckFiniteReflectionWeights

@[expose] public section

/-! # Genuine exponentially damped weights beyond the leading finite Poisson tails -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem modeFiniteCrossWeight_eq (k S : ℝ) :
    modeFiniteCrossWeight k S = modeReflectionRatio k S*modeFiniteDiagonalWeight k S := by
  unfold modeFiniteCrossWeight modeFiniteDiagonalWeight
  ring

/-- Exact separation of the identity principal weight from the diagonal
finite-neck weight. The remainder retains the original reflection ratio. -/
theorem modeFiniteDiagonalWeight_sub_one {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) :
    modeFiniteDiagonalWeight k S-1 = modeReflectionRatio k S*modeFiniteCrossWeight k S := by
  have hd := (modeReflectionRatio_one_sub_sq_pos hk hS).ne'
  unfold modeFiniteDiagonalWeight modeFiniteCrossWeight
  field_simp
  ring

theorem modeFiniteDiagonalWeight_sub_one_nonneg {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) :
    0 ≤ modeFiniteDiagonalWeight k S-1 := by
  rw [modeFiniteDiagonalWeight_sub_one hk hS]
  exact mul_nonneg (modeReflectionRatio_pos hk S).le (modeFiniteCrossWeight_nonneg hk hS)

/-- Exponential damping is for the genuine coefficient, uniformly in all
higher frequencies and neck lengths S>=1. -/
theorem modeFiniteDiagonalWeight_sub_one_exp_bound {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    |modeFiniteDiagonalWeight k S-1| ≤ 3*Real.exp (-2*k*S) := by
  rw [abs_of_nonneg (modeFiniteDiagonalWeight_sub_one_nonneg hk (by linarith)),
    modeFiniteDiagonalWeight_sub_one hk (by linarith)]
  have hb := mul_le_mul_of_nonneg_left (modeFiniteCrossWeight_le_one hk hS) (modeReflectionRatio_pos hk S).le
  exact (hb.trans_eq (mul_one _)).trans (modeEndRatio_le hk S)

theorem modeFiniteCrossWeight_exp_bound {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    |modeFiniteCrossWeight k S| ≤ 6*Real.exp (-2*k*S) := by
  rw [abs_of_nonneg (modeFiniteCrossWeight_nonneg hk (by linarith)),modeFiniteCrossWeight_eq]
  have hb := mul_le_mul_of_nonneg_left (modeFiniteDiagonalWeight_le_two hk hS) (modeReflectionRatio_pos hk S).le
  have he := mul_le_mul_of_nonneg_left (modeEndRatio_le hk S) (by norm_num : (0 : ℝ) ≤ 2)
  change 2*modeReflectionRatio k S ≤ 2*(3*Real.exp (-2*k*S)) at he
  nlinarith

end Steklov.Realization.Analytic.Neck
