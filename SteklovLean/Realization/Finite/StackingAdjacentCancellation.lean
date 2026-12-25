module

public import SteklovLean.Realization.Finite.StackingPairCancellation

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite

/-- Exact cancellation of ALL adjacent-interface weighted native kernel
interactions over any finite set of active one-based interface indices.
The same finite set is used in both sums, so endpoints have no exterior
interaction. No force or equilibrium identity is an input. -/
theorem stacking_adjacent_interaction_sum_zero (s : Finset ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) :
    (∑ i ∈ s, ∑ k ∈ s, if i+1=k ∨ k+1=i then
      (∑ j : Fin (n i), ∑ l : Fin (n k), waist i j * waist k l *
        deriv (boundaryArticleKernel (4/5))
          (Real.Angle.toReal (angle i j)-Real.Angle.toReal (angle k l))) else 0) = 0 := by
  classical
  let C : ℕ → ℕ → ℝ := fun i k =>
    ∑ j : Fin (n i), ∑ l : Fin (n k), waist i j * waist k l *
      deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (angle i j)-Real.Angle.toReal (angle k l))
  have hC (i k : ℕ) : C i k = - C k i :=
    stacking_cross_interaction_antisymm (angle i) (angle k) (waist i) (waist k)
  change (∑ i ∈ s, ∑ k ∈ s, if i+1=k ∨ k+1=i then C i k else 0) = 0
  have he : (∑ i ∈ s, ∑ k ∈ s, if i+1=k ∨ k+1=i then C i k else 0) =
      -(∑ i ∈ s, ∑ k ∈ s, if i+1=k ∨ k+1=i then C i k else 0) := by
    calc
      _ = ∑ k ∈ s, ∑ i ∈ s, if i+1=k ∨ k+1=i then C i k else 0 :=
        Finset.sum_comm
      _ = _ := by
        simp only [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro k hk
        by_cases ha : i+1=k ∨ k+1=i
        · have hb : k+1=i ∨ i+1=k := ha.symm
          simp only [ite_eq_left ha,ite_eq_left hb]
          exact hC k i
        · have hb : ¬(k+1=i ∨ i+1=k) := fun h => ha h.symm
          simp only [ite_eq_right ha,ite_eq_right hb,neg_zero]
  linarith

/-- Exact finite adjacency row, including missing endpoint neighbours. -/
theorem stacking_adjacent_row_sum (s : Finset ℕ) (f : ℕ → ℝ) (i : ℕ)
    (hi : 0 < i) :
    (∑ k ∈ s, if i+1=k ∨ k+1=i then f k else 0) =
      (if i-1 ∈ s then f (i-1) else 0) +
      (if i+1 ∈ s then f (i+1) else 0) := by
  have he (k : ℕ) : (if i+1=k ∨ k+1=i then f k else 0) =
      (if k=i-1 then f k else 0)+(if k=i+1 then f k else 0) := by
    have hh : (i+1=k ∨ k+1=i) ↔ (k=i-1 ∨ k=i+1) := by omega
    simp only [hh]
    by_cases hp : k=i-1
    · have hn : k ≠ i+1 := by omega
      simp [hp,hn]
    · by_cases hn : k=i+1
      · have hne : i+1 ≠ i-1 := by omega
        simp [hp,hn,hne]
      · simp [hp,hn]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

end SteklovLean.Realization.Finite


