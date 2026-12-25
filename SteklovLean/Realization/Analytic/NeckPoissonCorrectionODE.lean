module

public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionBounds

@[expose] public section

/-! # Actual tail derivatives and correction identities used in full jet estimates -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

def modeRightTailFirst (k S t : ℝ) : ℝ :=
  k*modeRightTail k S t - Real.exp (k*(t-S))*neckPotential t/(k-zeroField S)


theorem modeRightPoissonCorrectionSecond_eq {k : ℝ} (hk : 2 ≤ k) (S t : ℝ) :
    modeRightPoissonCorrectionSecond k S t =
      k^2*modeRightPoissonCorrection k S t - 2*neckPotential t*modeRightTail k S t := by
  have hd : k-zeroField S ≠ 0 := by
    have h := modeTailDenominator_lower hk S
    linarith
  rw [modeRightTail_poisson_decomposition hk]
  unfold modeRightPoissonCorrectionSecond modeRightPoissonCorrection
  field_simp
  ring

theorem modeRightPoissonCorrectionThird_eq {k : ℝ} (hk : 2 ≤ k) (S t : ℝ) :
    modeRightPoissonCorrectionThird k S t =
      k^2*modeRightPoissonCorrectionFirst k S t +
        4*zeroField t*neckPotential t*modeRightTail k S t - 2*neckPotential t*modeRightTailFirst k S t := by
  have hd : k-zeroField S ≠ 0 := by
    have h := modeTailDenominator_lower hk S
    linarith
  unfold modeRightTailFirst
  rw [modeRightTail_poisson_decomposition hk]
  unfold modeRightPoissonCorrectionThird modeRightPoissonCorrectionFirst modeRightPoissonCorrection
  field_simp
  ring

theorem abs_modeRightTailFirst_le {k S t : ℝ} (hk : 2 ≤ k) (ht : t ≤ S) :
    |modeRightTailFirst k S t| ≤ 2*k := by
  have hkpos : 0 < k := by linarith
  have hden : 0 < k-zeroField S := lt_of_lt_of_le (by linarith : 0 < k/2) (modeTailDenominator_lower hk S)
  have hv : |Real.exp (k*(t-S))*neckPotential t/(k-zeroField S)| ≤ 2/k := by
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
    have hb : Real.exp (k*(t-S))*|neckPotential t| ≤ 1 := by
      exact (mul_le_mul (modeTail_exp_le_one hkpos.le ht) (abs_neckPotential_le t)
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    apply (div_le_div_of_nonneg_right hb hden.le).trans
    exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 0 < k/2) (modeTailDenominator_lower hk S)).trans_eq (by field_simp)
  unfold modeRightTailFirst
  apply (abs_sub _ _).trans
  have hR := abs_modeRightTail_le_one hk ht
  rw [abs_mul, abs_of_pos hkpos]
  have hb : k*|modeRightTail k S t| ≤ k := by nlinarith
  have hf : 2/k ≤ k := (div_le_iff₀ hkpos).mpr (by nlinarith)
  linarith

theorem abs_modeRightPoissonCorrectionSecond_le {k S t : ℝ} (hk : 2 ≤ k) (ht : t ≤ S) :
    |modeRightPoissonCorrectionSecond k S t| ≤ 4 := by
  rw [modeRightPoissonCorrectionSecond_eq hk]
  apply (abs_sub _ _).trans
  have hC := abs_modeRightPoissonCorrection_le hk ht
  have hR := abs_modeRightTail_le_one hk ht
  have hV := abs_neckPotential_le t
  have hkpos : 0 < k := by linarith
  have hfirst : k^2*|modeRightPoissonCorrection k S t| ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hC (sq_nonneg k)
    have he : k^2*(2/k^2) = 2 := by field_simp
    nlinarith
  have hsecond : |neckPotential t| * |modeRightTail k S t| ≤ 1 := by
    exact (mul_le_mul hV hR (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [abs_mul, abs_of_nonneg (sq_nonneg k), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

theorem abs_modeRightPoissonCorrectionThird_le {k S t : ℝ} (hk : 2 ≤ k) (ht : t ≤ S) :
    |modeRightPoissonCorrectionThird k S t| ≤ 10*k := by
  rw [modeRightPoissonCorrectionThird_eq hk]
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) (le_refl _))
  have hkpos : 0 < k := by linarith
  have hC := abs_modeRightPoissonCorrectionFirst_le hk ht
  have hR := abs_modeRightTail_le_one hk ht
  have hR1 := abs_modeRightTailFirst_le hk ht
  have hV := abs_neckPotential_le t
  have hZ := abs_zeroField_le t
  have hfirst : k^2*|modeRightPoissonCorrectionFirst k S t| ≤ 4*k := by
    have h := mul_le_mul_of_nonneg_left hC (sq_nonneg k)
    have he : k^2*(4/k) = 4*k := by field_simp
    nlinarith
  have hmiddle : |zeroField t| * |neckPotential t| * |modeRightTail k S t| ≤ 1 := by
    have h := mul_le_mul (mul_le_mul hZ hV (abs_nonneg _) (by norm_num)) hR (abs_nonneg _) (by norm_num)
    simpa only [one_mul] using h
  have hlast : |neckPotential t| * |modeRightTailFirst k S t| ≤ 2*k := by
    exact (mul_le_mul hV hR1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  simp only [abs_mul, abs_of_nonneg (sq_nonneg k), abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

end Steklov.Realization.Analytic.Neck
