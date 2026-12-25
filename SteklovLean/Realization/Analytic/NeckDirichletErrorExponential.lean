module

public import SteklovLean.Realization.Analytic.NeckDirichletErrorMajorant

@[expose] public section

/-! # A length-independent exponential bound for the higher error majorant
The constant is an explicit convergent positive numerical series, independent
of S, α and the boundary functions. This is still a boundary-series result.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem neckPotential_le_four_exp (S : ℝ) : neckPotential S ≤ 4 * Real.exp (-2 * S) := by
  have hc : Real.exp S / 2 ≤ Real.cosh S := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-S)]
  have he : Real.exp (-S) * Real.exp S = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * Real.exp (-S) by positivity)
  have hi : (Real.cosh S)⁻¹ ≤ 2 * Real.exp (-S) := by
    apply (inv_le_iff_one_le_mul₀ (Real.cosh_pos S)).mpr
    nlinarith only [hm, he]
  have he2 : Real.exp (-S) ^ 2 = Real.exp (-2 * S) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [neckPotential_eq_sech_sq]
  calc
    _ ≤ (2 * Real.exp (-S)) ^ 2 := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hi
    _ = _ := by rw [mul_pow, he2]; norm_num

def dirichletErrorEnvelope (k : ℕ) : ℝ :=
  2 * (200 / ((k + 2 : ℕ) : ℝ) ^ 2 + 16 * Real.exp (-2 * ((k + 1 : ℕ) : ℝ)))

theorem dirichletErrorEnvelope_nonneg (k : ℕ) : 0 ≤ dirichletErrorEnvelope k := by
  unfold dirichletErrorEnvelope
  positivity

theorem summable_dirichletErrorEnvelope : Summable dirichletErrorEnvelope := by
  have hp : Summable (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have he : Summable (fun k : ℕ => Real.exp (-2 * ((k + 1 : ℕ) : ℝ))) := by
    have hs : Summable (fun k : ℕ => Real.exp ((k : ℝ) * (-2))) :=
      Real.summable_exp_nat_mul_iff.mpr (by norm_num)
    convert! (summable_nat_add_iff 1).mpr hs using 1
    ext k
    congr 1
    ring
  simpa only [dirichletErrorEnvelope, mul_one_div] using!
    ((hp.mul_left 200).add (he.mul_left 16)).mul_left 2

def dirichletHigherErrorConstant : ℝ := 1 + ∑' k, dirichletErrorEnvelope k

theorem dirichletHigherErrorConstant_pos : 0 < dirichletHigherErrorConstant := by
  have h : 0 ≤ ∑' k, dirichletErrorEnvelope k := tsum_nonneg dirichletErrorEnvelope_nonneg
  unfold dirichletHigherErrorConstant
  linarith

theorem dirichletErrorMajorant_le_envelope {S : ℝ} (hS : 1 ≤ S)
    {A B : ℝ} (hAB : 0 ≤ A + B) (k : ℕ) :
    dirichletErrorMajorant S A B k ≤
      (Real.exp (-2 * S) * (A + B)) * dirichletErrorEnvelope k := by
  have he : Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * S) ≤
      Real.exp (-2 * S) * Real.exp (-2 * ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
  have hp := div_le_div_of_nonneg_right (neckPotential_le_four_exp S)
    (sq_nonneg (((k + 2 : ℕ) : ℝ)))
  unfold dirichletErrorMajorant dirichletErrorEnvelope
  calc
    _ ≤ 2 * (50 * (4 * Real.exp (-2 * S)) / ((k + 2 : ℕ) : ℝ) ^ 2 +
        16 * (Real.exp (-2 * S) * Real.exp (-2 * ((k + 1 : ℕ) : ℝ)))) * (A + B) := by
      apply mul_le_mul_of_nonneg_right _ hAB
      have hp' := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 50 by norm_num)
      have he' := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 16 by norm_num)
      calc
        _ = 2 * (50 * (neckPotential S / ((k + 2 : ℕ) : ℝ) ^ 2) +
            16 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * S)) := by ring
        _ ≤ 2 * (50 * (4 * Real.exp (-2 * S) / ((k + 2 : ℕ) : ℝ) ^ 2) +
            16 * (Real.exp (-2 * S) * Real.exp (-2 * ((k + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (add_le_add hp' he') (by norm_num)
        _ = _ := by ring
    _ = _ := by ring

theorem tsum_dirichletErrorMajorant_exponential {S : ℝ} (hS : 1 ≤ S)
    {A B : ℝ} (hAB : 0 ≤ A + B) :
    (∑' k, dirichletErrorMajorant S A B k) ≤
      dirichletHigherErrorConstant * Real.exp (-2 * S) * (A + B) := by
  have h := Summable.tsum_le_tsum (dirichletErrorMajorant_le_envelope hS hAB)
    (summable_dirichletErrorMajorant (by linarith) A B)
    (summable_dirichletErrorEnvelope.mul_left (Real.exp (-2 * S) * (A + B)))
  rw [summable_dirichletErrorEnvelope.tsum_mul_left] at h
  have hfactor : 0 ≤ Real.exp (-2 * S) * (A + B) := mul_nonneg (Real.exp_pos _).le hAB
  calc
    _ ≤ (Real.exp (-2 * S) * (A + B)) * (∑' k, dirichletErrorEnvelope k) := h
    _ ≤ (Real.exp (-2 * S) * (A + B)) * dirichletHigherErrorConstant := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      unfold dirichletHigherErrorConstant
      linarith
    _ = _ := by ring

end Steklov.Realization.Analytic.Neck
