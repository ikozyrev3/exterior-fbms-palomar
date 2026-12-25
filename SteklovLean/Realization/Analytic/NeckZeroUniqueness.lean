module

public import SteklovLean.Realization.Analytic.NeckZeroODE

@[expose] public section

/-! # Radial homogeneous uniqueness and explicit nonresonance
The zero-mode determinant contains Z(S)Z♯(S). Its nonvanishing is explicit;
a universal long-neck threshold below guarantees it without an extra input.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Neck


theorem strictMono_zeroField : StrictMono zeroField :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_zeroField t).deriv, neckPotential_eq_sech_sq]
    exact sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos t))

theorem zeroField_pos {t : ℝ} (ht : 0 < t) : 0 < zeroField t := by
  have h := strictMono_zeroField ht
  simpa only [zeroField, Real.tanh_zero] using h


def zeroNonresonanceThreshold : ℝ := max 1 (2 / zeroField 1)


theorem sharpField_pos_of_long_neck {S : ℝ} (hS : zeroNonresonanceThreshold ≤ S) : 0 < sharpField S := by
  have hS1 : 1 ≤ S := (le_max_left 1 (2 / zeroField 1)).trans hS
  have hS2 : 2 / zeroField 1 ≤ S := (le_max_right 1 (2 / zeroField 1)).trans hS
  have hz := zeroField_pos (show (0 : ℝ) < 1 by norm_num)
  have hmul : 2 ≤ S * zeroField 1 := (div_le_iff₀ hz).mp hS2
  have hm := mul_le_mul_of_nonneg_left (strictMono_zeroField.monotone hS1) (show 0 ≤ S by linarith)
  change 0 < S * zeroField S - 1
  linarith


end Steklov.Realization.Analytic.Neck
