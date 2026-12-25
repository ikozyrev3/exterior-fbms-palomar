module

public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
public import SteklovLean.Realization.Finite.GreenDirectRemainder
public import SteklovLean.Realization.Finite.SelfForceDiagonal

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale


/-- The scalar radial derivative series equals the exact derivative
coefficient previously computed for the two-variable direct series. -/
theorem radial_derivative_series_at_pole (s : ℝ) :
    (∑' k : ℕ, greenDirectDerivative (k+2) s s) = radialSech s ^ 2 * radialW s / 8 := by
  have hp : 1 - radialW s ^ 2 = radialSech s ^ 2 := by nlinarith [radialSech_sq_add_radialW_sq s]
  have he : (fun k : ℕ => greenDirectDerivative (k+2) s s) =
      (fun k : ℕ => (radialSech s ^ 2 * radialW s / 2) *
        (1 / (((k+2 : ℕ) : ℝ) * (((k+2 : ℕ) : ℝ)^2 - 1)))) := by
    funext k
    simp only [greenDirectDerivative, le_refl, ite_true, sub_self, abs_zero, mul_zero,
      neg_zero, Real.exp_zero, one_mul, zero_add]
    rw [hp]
    have hk : (0 : ℝ) < ((k+2 : ℕ) : ℝ) := by positivity
    have hk2 : ((k+2 : ℕ) : ℝ)^2 - 1 ≠ 0 := by
      have hh : (2 : ℝ) ≤ ((k+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k+2)
      nlinarith
    field_simp
    <;> ring
  rw [he, (selfForce_direct_hasSum.mul_left (radialSech s ^ 2 * radialW s / 2)).tsum_eq]
  ring


end SteklovLean.Realization.Finite.BridgeScale


