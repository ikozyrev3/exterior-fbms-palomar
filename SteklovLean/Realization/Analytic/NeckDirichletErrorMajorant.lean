module

public import SteklovLean.Realization.Analytic.NeckFiniteDirichletHolderError
public import SteklovLean.Realization.Analytic.NeckHigherDiagonal

@[expose] public section

/-! # Summable C¹,α majorants for higher angular DtN errors
The coefficient bound is supplied here as a reusable intermediate inequality;
the preceding C²,α theorem derives it from actual coordinate derivatives.
-/
open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder

def dirichletErrorMajorant (S A B : ℝ) (k : ℕ) : ℝ :=
  2 * (50 * neckPotential S / ((k + 2 : ℕ) : ℝ) ^ 2 +
    16 * Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * S)) * (A + B)

theorem summable_dirichletErrorMajorant {S : ℝ} (hS : 0 < S) (A B : ℝ) :
    Summable (dirichletErrorMajorant S A B) := by
  have hp : Summable (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have he : Summable (fun k : ℕ => Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * S)) := by
    have hs : Summable (fun k : ℕ => Real.exp ((k : ℝ) * (-2 * S))) :=
      Real.summable_exp_nat_mul_iff.mpr (by linarith)
    convert! (summable_nat_add_iff 2).mpr hs using 1
    ext k
    congr 1
    ring
  have hs := ((hp.mul_left (50 * neckPotential S)).add (he.mul_left 16)).mul_left 2
  simpa only [dirichletErrorMajorant, mul_one_div] using! hs.mul_right (A + B)

theorem weighted_modeDirichlet_error_bound {S : ℝ} (hS : 1 ≤ S) {n : ℕ} (hn : 2 ≤ n)
    (α : ℝ≥0) (a b A B : ℝ)
    (ha : (n : ℝ) ^ (α : ℝ) * |a| ≤ A / (n : ℝ) ^ 2)
    (hb : (n : ℝ) ^ (α : ℝ) * |b| ≤ B / (n : ℝ) ^ 2) :
    (2 * (n : ℝ) ^ (α : ℝ) * (n : ℝ)) *
      (|modeDirichletErrorCoefficient false n S a b| + |modeDirichletErrorCoefficient true n S a b|) ≤
      2 * (50 * neckPotential S / (n : ℝ) ^ 2 + 16 * Real.exp (-2 * (n : ℝ) * S)) * (A + B) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 ≤ 50 * neckPotential S / (n : ℝ) + 16 * (n : ℝ) * Real.exp (-2 * (n : ℝ) * S) := by
    have := neckPotential_nonneg S
    positivity
  have hs : (n : ℝ) ^ (α : ℝ) * (|a| + |b|) ≤ (A + B) / (n : ℝ) ^ 2 := by
    rw [mul_add, add_div]
    exact add_le_add ha hb
  calc
    _ ≤ (2 * (n : ℝ) ^ (α : ℝ) * (n : ℝ)) *
        ((50 * neckPotential S / (n : ℝ) + 16 * (n : ℝ) * Real.exp (-2 * (n : ℝ) * S)) * (|a| + |b|)) :=
      mul_le_mul_of_nonneg_left (modeDN_pair_error (by exact_mod_cast hn) hS a b) (by positivity)
    _ = (2 * (n : ℝ) * (50 * neckPotential S / (n : ℝ) + 16 * (n : ℝ) * Real.exp (-2 * (n : ℝ) * S))) *
        ((n : ℝ) ^ (α : ℝ) * (|a| + |b|)) := by ring
    _ ≤ (2 * (n : ℝ) * (50 * neckPotential S / (n : ℝ) + 16 * (n : ℝ) * Real.exp (-2 * (n : ℝ) * S))) *
        ((A + B) / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

end Steklov.Realization.Analytic.Neck
