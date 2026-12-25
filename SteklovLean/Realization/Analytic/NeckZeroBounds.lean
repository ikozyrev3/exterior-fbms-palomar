module

public import SteklovLean.Realization.Analytic.NeckFiniteZero

@[expose] public section

/-! # Uniform C² bounds for the scalar zero-mode neck solution
All constants below are explicit and independent of the neck length S.
These are sup bounds, not the full angular Hölder estimate of lem:neckpart.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem abs_zeroField_le (σ : ℝ) : |zeroField σ| ≤ 1 :=
  (Real.abs_tanh_lt_one σ).le

theorem neckPotential_nonneg (σ : ℝ) : 0 ≤ neckPotential σ := by
  dsimp [neckPotential, zeroField]
  linarith [Real.tanh_sq_lt_one σ]

theorem abs_neckPotential_le (σ : ℝ) : |neckPotential σ| ≤ 1 := by
  rw [abs_of_nonneg (neckPotential_nonneg σ)]
  dsimp [neckPotential]
  nlinarith [sq_nonneg (zeroField σ)]

theorem abs_sharpField_le (σ : ℝ) : |sharpField σ| ≤ |σ| + 1 := by
  calc
    |sharpField σ| ≤ |σ * zeroField σ| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ |σ| + 1 := by
      rw [abs_mul, abs_one]
      nlinarith [mul_le_mul_of_nonneg_left (abs_zeroField_le σ) (abs_nonneg σ)]

theorem abs_sharpDerivative_le (σ : ℝ) : |sharpDerivative σ| ≤ 1 + |σ| := by
  calc
    |sharpDerivative σ| ≤ |zeroField σ| + |σ * neckPotential σ| := abs_add_le _ _
    _ ≤ 1 + |σ| := by
      rw [abs_mul]
      nlinarith [abs_zeroField_le σ,
        mul_le_mul_of_nonneg_left (abs_neckPotential_le σ) (abs_nonneg σ)]

theorem integral_bound {S B σ : ℝ} {f : ℝ → ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hσ : σ ∈ Set.Icc (-S) S) (hf : ∀ t ∈ Set.Icc (-S) S, |f t| ≤ B) :
    |∫ t in (0 : ℝ)..σ, f t| ≤ B * S := by
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) σ, ‖f t‖ ≤ B := by
    intro t ht
    have ht' : t ∈ Set.Icc (-S) S := by
      rcases le_total 0 σ with h | h
      · rw [Set.uIoc_of_le h] at ht
        exact ⟨by linarith [ht.1], ht.2.trans hσ.2⟩
      · rw [Set.uIoc_of_ge h] at ht
        exact ⟨by linarith [ht.1, hσ.1], by linarith [ht.2]⟩
    exact hf t ht'
  calc
    |∫ t in (0 : ℝ)..σ, f t| ≤ B * |σ| := by
      simpa only [Real.norm_eq_abs, sub_zero] using
        intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ ≤ B * S := mul_le_mul_of_nonneg_left (abs_le.mpr hσ) hB

theorem abs_zeroPotentialDerivative_le {S Q σ : ℝ} {q : ℝ → ℝ}
    (hS : 0 ≤ S) (hQ : 0 ≤ Q) (hσ : σ ∈ Set.Icc (-S) S)
    (hq : ∀ t ∈ Set.Icc (-S) S, |q t| ≤ Q) :
    |zeroPotentialDerivative q σ| ≤ (2 * S + 2) * Q * S := by
  have hA : |∫ t in (0 : ℝ)..σ, zeroField t * q t| ≤ Q * S := by
    apply integral_bound hS hQ hσ
    intro t ht
    rw [abs_mul]
    calc
      |zeroField t| * |q t| ≤ 1 * Q :=
        mul_le_mul (abs_zeroField_le t) (hq t ht) (abs_nonneg _) (by positivity)
      _ = Q := one_mul _
  have hB : |∫ t in (0 : ℝ)..σ, sharpField t * q t| ≤ (S + 1) * Q * S := by
    apply integral_bound hS (by positivity) hσ
    intro t ht
    rw [abs_mul]
    exact mul_le_mul ((abs_sharpField_le t).trans (by linarith [abs_le.mpr ht]))
      (hq t ht) (abs_nonneg _) (by positivity)
  have hD : |sharpDerivative σ| ≤ 1 + S :=
    (abs_sharpDerivative_le σ).trans (by linarith [abs_le.mpr hσ])
  calc
    |zeroPotentialDerivative q σ| ≤
        |sharpDerivative σ| * |∫ t in (0 : ℝ)..σ, zeroField t * q t| +
        |neckPotential σ| * |∫ t in (0 : ℝ)..σ, sharpField t * q t| := by
      simpa only [zeroPotentialDerivative, abs_mul] using
        abs_sub (sharpDerivative σ * (∫ t in (0 : ℝ)..σ, zeroField t * q t))
          (neckPotential σ * (∫ t in (0 : ℝ)..σ, sharpField t * q t))
    _ ≤ (1 + S) * (Q * S) + 1 * ((S + 1) * Q * S) :=
      add_le_add (mul_le_mul hD hA (abs_nonneg _) (by positivity))
        (mul_le_mul (abs_neckPotential_le σ) hB (abs_nonneg _) (by positivity))
    _ = (2 * S + 2) * Q * S := by ring

theorem abs_deriv_finiteZeroSolution_le {S Q : ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (σ : Set.Icc (-S) S) :
    |deriv (finiteZeroSolution hS q) σ| ≤ (2 * S + 2) * Q * S := by
  rw [show deriv (finiteZeroSolution hS q) σ =
    zeroPotentialDerivative (extendNeckSource hS q) σ from
      (hasDerivAt_zeroPotential (continuous_extendNeckSource hS hq) σ).deriv]
  exact abs_zeroPotentialDerivative_le hS hQ σ.property fun t _ =>
    abs_extendNeckSource_le hS hbound t

theorem abs_second_deriv_finiteZeroSolution_le {S Q : ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (σ : Set.Icc (-S) S) :
    |deriv (deriv (finiteZeroSolution hS q)) σ| ≤ Q + 2 * ((2 * S + 2) * Q * S) := by
  have heq := finiteZeroSolution_equation hS hq σ
  unfold zeroJacobi at heq
  have hu := abs_finiteZeroSolution_le hS hQ hbound σ
  have hv := abs_neckPotential_le (σ : ℝ)
  have hd : deriv (deriv (finiteZeroSolution hS q)) σ =
      q σ - 2 * neckPotential σ * finiteZeroSolution hS q σ := by linarith
  rw [hd]
  calc
    |q σ - 2 * neckPotential σ * finiteZeroSolution hS q σ| ≤
        |q σ| + |2 * neckPotential σ * finiteZeroSolution hS q σ| := abs_sub _ _
    _ ≤ Q + 2 * ((2 * S + 2) * Q * S) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm := mul_le_mul hv hu (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      nlinarith [hbound σ]

/-- A single explicit bound for the scalar C² sup norm. It also bounds the
value and ordinary derivative at either end. No Hölder seminorm is included. -/
theorem finiteZeroSolution_c2_bound {S Q : ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    {q : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hbound : ∀ t, |q t| ≤ Q)
    (σ : Set.Icc (-S) S) :
    |finiteZeroSolution hS q σ| + |deriv (finiteZeroSolution hS q) σ| +
      |deriv (deriv (finiteZeroSolution hS q)) σ| ≤ 8 * (1 + S) ^ 2 * Q := by
  have h0 := abs_finiteZeroSolution_le hS hQ hbound σ
  have h1 := abs_deriv_finiteZeroSolution_le hS hQ hq hbound σ
  have h2 := abs_second_deriv_finiteZeroSolution_le hS hQ hq hbound σ
  nlinarith [mul_nonneg hS hQ]

end Steklov.Realization.Analytic.Neck
