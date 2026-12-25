module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import SteklovLean.Realization.Finite.StackingFields

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite

/-- Integrate the prescribed half differences before imposing the sheet gauge. -/
def stackingGrowthPrimitive (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * ∑ r ∈ Finset.Ico 1 k, h r

/-- Subtract the sheet average, retaining every prescribed half difference. -/
def stackingGrowthFromHeights (ell : ℕ) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  stackingGrowthPrimitive h k -
    (ell : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 ell, stackingGrowthPrimitive h r

theorem stackingGrowthPrimitive_succ (h : ℕ → ℝ) (i : ℕ) (hi : 1 ≤ i) :
    stackingGrowthPrimitive h (i+1) = stackingGrowthPrimitive h i + 2*h i := by
  unfold stackingGrowthPrimitive
  rw [Finset.sum_Ico_succ_top hi]
  ring

theorem stackingGrowthFromHeights_halfGap (ell : ℕ) (h : ℕ → ℝ)
    (i : ℕ) (hi : 1 ≤ i) :
    stackingHalfGapHeight (stackingGrowthFromHeights ell h) i = h i := by
  unfold stackingHalfGapHeight stackingGrowthFromHeights
  rw [stackingGrowthPrimitive_succ h i hi]
  ring

theorem stackingGrowthFromHeights_sum (ell : ℕ) (hell : 0 < ell) (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 ell, stackingGrowthFromHeights ell h k = 0 := by
  have he : (ell : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hell)
  simp only [stackingGrowthFromHeights, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Nat.card_Icc]
  have hc : ell + 1 - 1 = ell := by omega
  rw [hc]
  field_simp
  ring


end SteklovLean.Realization.Finite
