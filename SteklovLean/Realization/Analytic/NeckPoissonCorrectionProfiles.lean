module

public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionODE

@[expose] public section

/-! # Three normalized genuine correction profiles control the entire C² jet -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck

/-- Normalization makes all profiles uniformly bounded: k² C, k C', C''. -/
def rightCorrectionProfile (k S : ℝ) (j : Fin 3) (t : ℝ) : ℝ :=
  ![k^2*modeRightPoissonCorrection k S t,
    k*modeRightPoissonCorrectionFirst k S t, modeRightPoissonCorrectionSecond k S t] j

def rightCorrectionProfileDerivative (k S : ℝ) (j : Fin 3) (t : ℝ) : ℝ :=
  ![k^2*modeRightPoissonCorrectionFirst k S t,
    k*modeRightPoissonCorrectionSecond k S t, modeRightPoissonCorrectionThird k S t] j

theorem hasDerivAt_rightCorrectionProfile (k S : ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (rightCorrectionProfile k S j) (rightCorrectionProfileDerivative k S j t) t := by
  fin_cases j
  · exact (hasDerivAt_modeRightPoissonCorrection k S t).const_mul (k^2)
  · exact (hasDerivAt_modeRightPoissonCorrectionFirst k S t).const_mul k
  · exact hasDerivAt_modeRightPoissonCorrectionSecond k S t

theorem abs_rightCorrectionProfile_le {k S t : ℝ} (hk : 2 ≤ k) (ht : t ≤ S) (j : Fin 3) :
    |rightCorrectionProfile k S j t| ≤ 4 := by
  have hkpos : 0 < k := by linarith
  fin_cases j
  · change |k^2*modeRightPoissonCorrection k S t| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg k)]
    have h := mul_le_mul_of_nonneg_left (abs_modeRightPoissonCorrection_le hk ht) (sq_nonneg k)
    have he : k^2*(2/k^2) = 2 := by field_simp
    nlinarith
  · change |k*modeRightPoissonCorrectionFirst k S t| ≤ _
    rw [abs_mul, abs_of_pos hkpos]
    have h := mul_le_mul_of_nonneg_left (abs_modeRightPoissonCorrectionFirst_le hk ht) hkpos.le
    have he : k*(4/k) = 4 := by field_simp
    nlinarith
  · exact abs_modeRightPoissonCorrectionSecond_le hk ht

theorem abs_rightCorrectionProfileDerivative_le {k S t : ℝ}
    (hk : 2 ≤ k) (ht : t ≤ S) (j : Fin 3) :
    |rightCorrectionProfileDerivative k S j t| ≤ 10*k := by
  have hkpos : 0 < k := by linarith
  fin_cases j
  · change |k^2*modeRightPoissonCorrectionFirst k S t| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg k)]
    have h := mul_le_mul_of_nonneg_left (abs_modeRightPoissonCorrectionFirst_le hk ht) (sq_nonneg k)
    have he : k^2*(4/k) = 4*k := by field_simp
    nlinarith
  · change |k*modeRightPoissonCorrectionSecond k S t| ≤ _
    rw [abs_mul, abs_of_pos hkpos]
    have h := mul_le_mul_of_nonneg_left (abs_modeRightPoissonCorrectionSecond_le hk ht) hkpos.le
    nlinarith
  · exact abs_modeRightPoissonCorrectionThird_le hk ht

theorem rightCorrectionProfile_lipschitz {k S s t : ℝ}
    (hk : 2 ≤ k) (hs : s ≤ S) (ht : t ≤ S) (j : Fin 3) :
    |rightCorrectionProfile k S j t-rightCorrectionProfile k S j s| ≤ (10*k)*|t-s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ Set.Iic S) => (hasDerivAt_rightCorrectionProfile k S j x).hasDerivWithinAt)
    (fun x (hx : x ∈ Set.Iic S) => abs_rightCorrectionProfileDerivative_le hk hx j)
    (convex_Iic S) hs ht
  simpa only [Real.norm_eq_abs] using! h

end Steklov.Realization.Analytic.Neck
