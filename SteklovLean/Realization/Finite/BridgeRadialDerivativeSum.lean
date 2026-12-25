module

public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
public import SteklovLean.Realization.Finite.GreenDirectRemainder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale


/-- The radial derivative series converges absolutely at every pair of heights. -/
theorem radial_derivative_summable (t s : ℝ) :
    Summable (fun k : ℕ => greenDirectDerivative (k+2) t s) := by
  have hg : Summable (fun n : ℕ => 3 / (n : ℝ)^2) := by
    simpa only [mul_one_div] using ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 3)
  have hs : Summable (fun k : ℕ => 3 / ((k+2 : ℕ) : ℝ)^2) := by
    simpa only [Function.comp_def] using hg.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun k : ℕ => k+2))
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro k
  simpa only [Real.norm_eq_abs] using greenDirectDerivative_bound (n := k+2) (by omega) t s


end SteklovLean.Realization.Finite.BridgeScale


