module

public import SteklovLean.Realization.Analytic.NeckHigherCoupling

@[expose] public section

/-! # Uniform higher-mode diagonal error
The exact DtN decomposition yields a local potential term and an exponentially
small cross-end term, uniformly for real k≥2 and S≥1.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem modeLocalPotential_le {k : ℝ} (hk : 2 ≤ k) (S : ℝ) :
    neckPotential S / (k - zeroField S) ≤ 2 * neckPotential S / k := by
  have hZ : zeroField S ≤ 1 := (le_abs_self _).trans (abs_zeroField_le S)
  have hk0 : 0 < k := by linarith
  have hden : 0 < k - zeroField S := by linarith
  apply (div_le_div_iff₀ hden hk0).2
  have h := mul_nonneg (neckPotential_nonneg S)
    (show 0 ≤ k - 2 * zeroField S by linarith)
  nlinarith

theorem modeEndRatio_le {k : ℝ} (hk : 2 ≤ k) (S : ℝ) :
    modeDecaying k S / modeGrowing k S ≤ 3 * Real.exp (-2 * k * S) := by
  apply (div_le_iff₀ (modeGrowing_pos hk S)).2
  nlinarith [modeDecaying_le_growing_exp hk S]

theorem modeDiagonalInteraction_le {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    modeDNCoupling k S * (modeDecaying k S / modeGrowing k S) ≤
      48 * k * Real.exp (-4 * k * S) := by
  have hr : 0 ≤ modeDecaying k S / modeGrowing k S := by
    apply div_nonneg _ (modeGrowing_pos hk S).le
    rw [modeDecaying_reflection]
    exact (modeGrowing_pos hk _).le
  have hm := mul_le_mul (modeDNCoupling_le hk hS) (modeEndRatio_le hk S) hr (by positivity)
  have he : Real.exp (-2 * k * S) * Real.exp (-2 * k * S) =
      Real.exp (-4 * k * S) := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith [congrArg (fun x : ℝ => 48 * k * x) he]

/-- Explicit two-term diagonal error before absorbing the cross-end term. -/
theorem modeDNDiagonal_error_split {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    |modeDNDiagonal k S - k| ≤
      2 * neckPotential S / k + 48 * k * Real.exp (-4 * k * S) := by
  rw [modeDNDiagonal_decomposition hk (by linarith)]
  have ha : 0 ≤ neckPotential S / (k - zeroField S) := by
    apply div_nonneg (neckPotential_nonneg S)
    have h := abs_zeroField_le S
    have h' := le_abs_self (zeroField S)
    linarith
  have hb : 0 ≤ modeDNCoupling k S * (modeDecaying k S / modeGrowing k S) := by
    apply mul_nonneg (modeDNCoupling_pos hk (by linarith)).le
    apply div_nonneg _ (modeGrowing_pos hk S).le
    rw [modeDecaying_reflection]
    exact (modeGrowing_pos hk _).le
  have ht := abs_sub (modeDNCoupling k S * (modeDecaying k S / modeGrowing k S))
    (neckPotential S / (k - zeroField S))
  have he : k - neckPotential S / (k - zeroField S) +
      modeDNCoupling k S * (modeDecaying k S / modeGrowing k S) - k =
      modeDNCoupling k S * (modeDecaying k S / modeGrowing k S) -
      neckPotential S / (k - zeroField S) := by ring
  rw [he, abs_of_nonneg hb, abs_of_nonneg ha] at *
  linarith [modeLocalPotential_le hk S, modeDiagonalInteraction_le hk hS]

/-- The model potential dominates the elementary end exponential. -/
theorem exp_neg_twice_le_neckPotential {S : ℝ} (hS : 0 ≤ S) :
    Real.exp (-2 * S) ≤ neckPotential S := by
  have hc : Real.cosh S ≤ Real.exp S := by
    linarith [Real.cosh_add_sinh S, Real.sinh_nonneg_iff.mpr hS]
  have he : Real.exp (2 * S) = Real.exp S ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq : Real.cosh S ^ 2 ≤ Real.exp (2 * S) := by
    rw [he]
    nlinarith [Real.cosh_pos S, Real.exp_pos S]
  have hv : neckPotential S * Real.cosh S ^ 2 = 1 := by
    rw [neckPotential_eq_sech_sq]
    have hn := (Real.cosh_pos S).ne'
    field_simp
  have hm := mul_le_mul_of_nonneg_right hsq (neckPotential_nonneg S)
  have hb : 1 ≤ Real.exp (2 * S) * neckPotential S := by nlinarith
  have hi : Real.exp (2 * S) * Real.exp (-2 * S) = 1 := by
    have ha : 2 * S + -2 * S = 0 := by ring
    rw [← Real.exp_add, ha, Real.exp_zero]
  have hm' := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-2 * S)).le
  nlinarith [congrArg (fun x : ℝ => x * neckPotential S) hi]

/-- The cross-end exponential absorbs even the square of the frequency. -/
theorem mode_frequency_damping {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    k ^ 2 * Real.exp (-4 * k * S) ≤ neckPotential S := by
  have hkS : k ≤ k * S := by nlinarith
  have hexp : k ≤ Real.exp (k * S) := by linarith [Real.add_one_le_exp (k * S)]
  have he : Real.exp (2 * k * S) = Real.exp (k * S) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq : k ^ 2 ≤ Real.exp (2 * k * S) := by
    rw [he]
    nlinarith [Real.exp_pos (k * S)]
  have hm := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-4 * k * S)).le
  have hc : Real.exp (2 * k * S) * Real.exp (-4 * k * S) = Real.exp (-2 * k * S) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hc] at hm
  have hmon : Real.exp (-2 * k * S) ≤ Real.exp (-2 * S) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  exact hm.trans (hmon.trans (exp_neg_twice_le_neckPotential (by linarith)))

/-- The diagonal error has exactly the frequency/potential order stated in
the article, with numerical constant 50 uniform in k and S. -/
theorem modeDNDiagonal_error {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    |modeDNDiagonal k S - k| ≤ 50 * neckPotential S / k := by
  have hk0 : 0 < k := by linarith
  have hx : 48 * k * Real.exp (-4 * k * S) ≤ 48 * neckPotential S / k := by
    apply (le_div_iff₀ hk0).2
    nlinarith [mode_frequency_damping hk hS]
  calc
    |modeDNDiagonal k S - k| ≤
        2 * neckPotential S / k + 48 * k * Real.exp (-4 * k * S) :=
      modeDNDiagonal_error_split hk hS
    _ ≤ 2 * neckPotential S / k + 48 * neckPotential S / k := by linarith
    _ = 50 * neckPotential S / k := by ring

theorem modeDN_left_error {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) (a b : ℝ) :
    |-deriv (modeDirichlet k S a b) (-S) - k * a| ≤
      (50 * neckPotential S / k) * |a| + (16 * k * Real.exp (-2 * k * S)) * |b| := by
  rw [modeDN_left hk (by linarith)]
  have heq : modeDNDiagonal k S * a - modeDNCoupling k S * b - k * a =
      (modeDNDiagonal k S - k) * a - modeDNCoupling k S * b := by ring
  rw [heq]
  have ht := abs_sub ((modeDNDiagonal k S - k) * a) (modeDNCoupling k S * b)
  have hcp : 0 < modeDNCoupling k S := modeDNCoupling_pos hk (by linarith)
  simp only [abs_mul, abs_of_pos hcp] at ht
  have hd := mul_le_mul_of_nonneg_right (modeDNDiagonal_error hk hS) (abs_nonneg a)
  have hc := mul_le_mul_of_nonneg_right (modeDNCoupling_le hk hS) (abs_nonneg b)
  linarith

theorem modeDN_right_error {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) (a b : ℝ) :
    |deriv (modeDirichlet k S a b) S - k * b| ≤
      (16 * k * Real.exp (-2 * k * S)) * |a| + (50 * neckPotential S / k) * |b| := by
  rw [modeDN_right hk (by linarith)]
  have heq : -modeDNCoupling k S * a + modeDNDiagonal k S * b - k * b =
      (modeDNDiagonal k S - k) * b - modeDNCoupling k S * a := by ring
  rw [heq]
  have ht := abs_sub ((modeDNDiagonal k S - k) * b) (modeDNCoupling k S * a)
  have hcp : 0 < modeDNCoupling k S := modeDNCoupling_pos hk (by linarith)
  simp only [abs_mul, abs_of_pos hcp] at ht
  have hd := mul_le_mul_of_nonneg_right (modeDNDiagonal_error hk hS) (abs_nonneg b)
  have hc := mul_le_mul_of_nonneg_right (modeDNCoupling_le hk hS) (abs_nonneg a)
  linarith

/-- The scalar two-end error as an l¹ matrix bound, before angular summation. -/
theorem modeDN_pair_error {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) (a b : ℝ) :
    |-deriv (modeDirichlet k S a b) (-S) - k * a| +
      |deriv (modeDirichlet k S a b) S - k * b| ≤
      (50 * neckPotential S / k + 16 * k * Real.exp (-2 * k * S)) * (|a| + |b|) := by
  nlinarith [modeDN_left_error hk hS a b, modeDN_right_error hk hS a b]

end Steklov.Realization.Analytic.Neck
