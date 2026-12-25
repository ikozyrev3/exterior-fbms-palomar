module

public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionDerivatives

@[expose] public section

/-! # Uniform frequency gain for the genuine Jacobi-to-Poisson correction -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem modeTailDenominator_lower {k : ℝ} (hk : 2 ≤ k) (S : ℝ) :
    k/2 ≤ k-zeroField S := by
  have hz := (le_abs_self (zeroField S)).trans (abs_zeroField_le S)
  linarith

theorem modeTail_exp_le_one {k S t : ℝ} (hk : 0 ≤ k) (ht : t ≤ S) :
    Real.exp (k*(t-S)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr ht))

theorem modeTail_distance_damping {k S t : ℝ} (hk : 0 < k) :
    Real.exp (k*(t-S)) * (S-t) ≤ 1/k := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (k*(S-t)))
    (Real.exp_pos (k*(t-S))).le
  have he : Real.exp (k*(S-t))*Real.exp (k*(t-S)) = 1 := by
    rw [← Real.exp_add, show k*(S-t)+k*(t-S) = 0 by ring, Real.exp_zero]
  rw [he] at h
  apply (le_div_iff₀ hk).mpr
  nlinarith [Real.exp_pos (k*(t-S))]

theorem abs_modeRightPoissonCorrection_le {k S t : ℝ} (hk : 2 ≤ k) (ht : t ≤ S) :
    |modeRightPoissonCorrection k S t| ≤ 2/k^2 := by
  have hkpos : 0 < k := by linarith
  have hden : 0 < k-zeroField S := lt_of_lt_of_le (by linarith : 0 < k/2) (modeTailDenominator_lower hk S)
  have hb := mul_le_mul_of_nonneg_left (abs_zeroField_end_difference_le ht)
    (Real.exp_pos (k*(t-S))).le
  have hn := hb.trans (modeTail_distance_damping (S := S) (t := t) hkpos)
  unfold modeRightPoissonCorrection
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
  apply (div_le_div_of_nonneg_right hn hden.le).trans
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1/k)
    (by linarith : 0 < k/2) (modeTailDenominator_lower hk S)).trans_eq (by field_simp)

theorem abs_modeRightTail_le_one {k S t : ℝ} (hk : 2 ≤ k) (ht : t ≤ S) :
    |modeRightTail k S t| ≤ 1 := by
  have hp := modeGrowing_pos hk t
  have hden := modeGrowing_pos hk S
  have hm := (strictMono_modeGrowing hk).monotone ht
  unfold modeRightTail
  rw [abs_of_pos (div_pos hp hden)]
  exact (div_le_one hden).mpr hm

theorem abs_modeRightPoissonCorrectionFirst_le {k S t : ℝ} (hk : 2 ≤ k) (ht : t ≤ S) :
    |modeRightPoissonCorrectionFirst k S t| ≤ 4/k := by
  have hkpos : 0 < k := by linarith
  have hden : 0 < k-zeroField S := lt_of_lt_of_le (by linarith : 0 < k/2) (modeTailDenominator_lower hk S)
  have hE := modeTail_exp_le_one hkpos.le ht
  have hD := modeTail_distance_damping (S := S) (t := t) hkpos
  have hZ := abs_zeroField_end_difference_le ht
  have hV := abs_neckPotential_le t
  have hb : |k*(zeroField S-zeroField t)-neckPotential t| ≤ k*(S-t)+1 :=
    (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hkpos]; nlinarith)
  unfold modeRightPoissonCorrectionFirst
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) hden.le).trans
  apply (div_le_iff₀ hden).mpr
  have hdk : Real.exp (k*(t-S))*(S-t)*k ≤ 1 := (le_div_iff₀ hkpos).mp hD
  have hd := modeTailDenominator_lower hk S
  have hnum : Real.exp (k*(t-S))*(k*(S-t)+1) ≤ 2 := by nlinarith
  apply hnum.trans
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hkpos).mpr (by linarith)

end Steklov.Realization.Analytic.Neck
