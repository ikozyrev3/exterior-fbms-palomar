module

public import SteklovLean.Realization.Analytic.NeckHigherDiagonal
public import SteklovLean.Realization.Analytic.NeckPoissonTailDecomposition

@[expose] public section

/-! # Uniform genuine reflection weights for the finite Jacobi neck solution -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem modeReflectionRatio_le_half {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    modeReflectionRatio k S ≤ 1/2 := by
  have he2 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have he4 : 9 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2+2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (2 : ℝ)]
  have hkS : 4 ≤ 2*k*S := by nlinarith
  have he : 9 ≤ Real.exp (2*k*S) := he4.trans (Real.exp_le_exp.mpr hkS)
  have hi : Real.exp (2*k*S)*Real.exp (-2*k*S) = 1 := by
    rw [← Real.exp_add, show 2*k*S+(-2*k*S) = 0 by ring, Real.exp_zero]
  have hb := mul_le_mul_of_nonneg_right he (Real.exp_pos (-2*k*S)).le
  rw [hi] at hb
  exact (modeEndRatio_le hk S).trans (by nlinarith)

def modeFiniteDiagonalWeight (k S : ℝ) : ℝ := 1/(1-(modeReflectionRatio k S)^2)

def modeFiniteCrossWeight (k S : ℝ) : ℝ := modeReflectionRatio k S/(1-(modeReflectionRatio k S)^2)

theorem modeFiniteDiagonalWeight_nonneg {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) :
    0 ≤ modeFiniteDiagonalWeight k S :=
  div_nonneg (by norm_num) (modeReflectionRatio_one_sub_sq_pos hk hS).le

theorem modeFiniteDiagonalWeight_le_two {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    modeFiniteDiagonalWeight k S ≤ 2 := by
  have h0 := modeReflectionRatio_pos hk S
  have h1 := modeReflectionRatio_le_half hk hS
  unfold modeFiniteDiagonalWeight
  apply (div_le_iff₀ (modeReflectionRatio_one_sub_sq_pos hk (by linarith))).mpr
  nlinarith

theorem modeFiniteCrossWeight_nonneg {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) :
    0 ≤ modeFiniteCrossWeight k S :=
  div_nonneg (modeReflectionRatio_pos hk S).le (modeReflectionRatio_one_sub_sq_pos hk hS).le

theorem modeFiniteCrossWeight_le_one {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    modeFiniteCrossWeight k S ≤ 1 := by
  have h0 := modeReflectionRatio_pos hk S
  have h1 := modeReflectionRatio_le_half hk hS
  unfold modeFiniteCrossWeight
  apply (div_le_iff₀ (modeReflectionRatio_one_sub_sq_pos hk (by linarith))).mpr
  nlinarith

/-- Exact amplitudes retain the genuine frequency-dependent reflection
weights, rather than replacing them by scalar model constants. -/
theorem modeDirichlet_weighted_tail_decomposition {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) (a b t : ℝ) :
    modeDirichlet k S a b t =
      (modeFiniteDiagonalWeight k S*b-modeFiniteCrossWeight k S*a)*modeRightTail k S t +
      (modeFiniteDiagonalWeight k S*a-modeFiniteCrossWeight k S*b)*modeLeftTail k S t := by
  rw [modeDirichlet_tail_decomposition hk hS]
  unfold modeFiniteDiagonalWeight modeFiniteCrossWeight
  ring

end Steklov.Realization.Analytic.Neck
