module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.BoundaryKernelDiagonalSeries

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The actual higher-order Robin correction converges absolutely for
all angles and every admissible shifted parameter. -/
theorem boundaryKernelCubicCorrection_summable {a : ℝ} (ha : -1 < a) (θ : ℝ) :
    Summable (fun k : ℕ => (a^2/((((k+1:ℕ):ℝ)^2)*(((k+1:ℕ):ℝ)+a))) *
      Real.cos (((k+1:ℕ):ℝ)*θ)) := by
  let m := min 1 (1+a)
  have hm : 0 < m := (boundaryKernelDiagonal_denominator_lower ha 0).1
  have hrec : Summable (fun k : ℕ => (a^2/m)*(1/(((k+1:ℕ):ℝ)^2))) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))).mul_left _
  apply hrec.of_norm_bounded
  intro k
  let n : ℝ := ((k+1:ℕ):ℝ)
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hnpos : 0 < n := by linarith
  have hl : m*n ≤ n+a := (boundaryKernelDiagonal_denominator_lower ha k).2
  have hp : 0 < n+a := (mul_pos hm hnpos).trans_le hl
  have hden : m*n^2 ≤ n^2*(n+a) := by
    have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg n)
    nlinarith [mul_nonneg hm.le (mul_nonneg hnpos.le (sub_nonneg.mpr hn))]
  have hmden : 0 < m*n^2 := by positivity
  change ‖(a^2/(n^2*(n+a)))*Real.cos (n*θ)‖ ≤ (a^2/m)*(1/n^2)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ a^2/(n^2*(n+a)) by positivity)]
  calc
    _ ≤ a^2/(n^2*(n+a)) := mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    _ ≤ a^2/(m*n^2) := div_le_div_of_nonneg_left (sq_nonneg a) hmden hden
    _ = _ := by field_simp


end SteklovLean.Realization.Finite


