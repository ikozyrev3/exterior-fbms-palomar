module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Zero angular mode of a model neck

The exact kernel and its polynomial bound used in the proof of `lem:neckpart`,
pinned realization source lines 1630–1642. These results concern scalar functions
on the real neck coordinate, before Hölder regularity or summation over modes.
They do not assert the full particular-neck-solution lemma.
-/

noncomputable section

namespace Steklov.Realization.Analytic.Neck

/-- Rotational Jacobi field `Z` in the article. -/
def zeroField (σ : ℝ) : ℝ := Real.tanh σ

/-- Second rotational Jacobi field `Z♯` in the article. -/
def sharpField (σ : ℝ) : ℝ := σ * Real.tanh σ - 1

/-- Variation-of-parameters kernel, with the article's order and signs. -/
def zeroKernel (σ t : ℝ) : ℝ :=
  sharpField σ * zeroField t - zeroField σ * sharpField t

theorem zeroKernel_eq (σ t : ℝ) :
    zeroKernel σ t = (σ - t) * Real.tanh σ * Real.tanh t +
      Real.tanh σ - Real.tanh t := by
  unfold zeroKernel sharpField zeroField
  ring


/-- The global estimate in the first sentence of the proof of `lem:neckpart`. -/
theorem abs_zeroKernel_le (σ t : ℝ) : |zeroKernel σ t| ≤ |σ - t| + 2 := by
  have hσ : |Real.tanh σ| ≤ 1 := (Real.abs_tanh_lt_one σ).le
  have ht : |Real.tanh t| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have hprod : |(σ - t) * Real.tanh σ * Real.tanh t| ≤ |σ - t| := by
    rw [abs_mul, abs_mul]
    calc
      |σ - t| * |Real.tanh σ| * |Real.tanh t| ≤ |σ - t| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hσ (abs_nonneg _)) ht
          (abs_nonneg _) (by positivity)
      _ = |σ - t| := by ring
  rw [zeroKernel_eq]
  calc
    |(σ - t) * Real.tanh σ * Real.tanh t + Real.tanh σ - Real.tanh t| ≤
        |(σ - t) * Real.tanh σ * Real.tanh t + Real.tanh σ| + |Real.tanh t| :=
      abs_sub _ _
    _ ≤ |(σ - t) * Real.tanh σ * Real.tanh t| + |Real.tanh σ| +
        |Real.tanh t| := by
      have h := abs_add_le ((σ - t) * Real.tanh σ * Real.tanh t) (Real.tanh σ)
      linarith
    _ ≤ |σ - t| + 2 := by linarith

/-- Kernel estimate on the entire finite neck, uniform in its length. -/
theorem abs_zeroKernel_le_on_neck {S σ t : ℝ} (hσ : σ ∈ Set.Icc (-S) S)
    (ht : t ∈ Set.Icc (-S) S) : |zeroKernel σ t| ≤ 2 * S + 2 := by
  have hdist : |σ - t| ≤ 2 * S := abs_le.mpr ⟨by linarith [hσ.1, ht.2],
    by linarith [hσ.2, ht.1]⟩
  exact (abs_zeroKernel_le σ t).trans (by linarith)

/-- Scalar zero-mode potential with Cauchy basepoint at the waist. -/
noncomputable def zeroPotential (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..σ, zeroKernel σ t * q t

@[simp] theorem zeroPotential_waist (q : ℝ → ℝ) : zeroPotential q 0 = 0 := by
  simp [zeroPotential]

/-- The elementary quadratic height bound, before derivative and Hölder estimates.
The source bound is on the entire neck; the integral runs only from the waist.
No boundary conditions or source projection are hidden in the hypotheses. -/
theorem abs_zeroPotential_le {S Q σ : ℝ} {q : ℝ → ℝ} (hS : 0 ≤ S) (hQ : 0 ≤ Q)
    (hσ : σ ∈ Set.Icc (-S) S) (hq : ∀ t ∈ Set.Icc (-S) S, |q t| ≤ Q) :
    |zeroPotential q σ| ≤ (2 * S + 2) * Q * S := by
  have hσabs : |σ| ≤ S := abs_le.mpr hσ
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) σ,
      ‖zeroKernel σ t * q t‖ ≤ (2 * S + 2) * Q := by
    intro t ht
    have ht' : t ∈ Set.Icc (-S) S := by
      rcases le_total 0 σ with h | h
      · rw [Set.uIoc_of_le h] at ht
        exact ⟨by linarith [ht.1], ht.2.trans hσ.2⟩
      · rw [Set.uIoc_of_ge h] at ht
        exact ⟨by linarith [ht.1, hσ.1], by linarith [ht.2]⟩
    simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_mul (abs_zeroKernel_le_on_neck hσ ht') (hq t ht')
        (abs_nonneg _) (by positivity)
  calc
    |zeroPotential q σ| ≤ (2 * S + 2) * Q * |σ| := by
      simpa only [zeroPotential, Real.norm_eq_abs, sub_zero] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ ≤ (2 * S + 2) * Q * S := mul_le_mul_of_nonneg_left hσabs (by positivity)

end Steklov.Realization.Analytic.Neck
