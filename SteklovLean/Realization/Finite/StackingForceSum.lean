module

public import SteklovLean.Realization.Finite.StackingAdjacentCancellation
public import SteklovLean.Realization.Finite.StackingForceFormula

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Actual waist-squared force sum on one interface reduces to its two
neighbour interactions; all own-interface interactions cancel exactly. -/
theorem stacking_interface_weighted_force_sum (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (i : ℕ) (hi : 0 < i ∧ i < ell)
    (hinj : Function.Injective (angle i))
    (hprev : 0 < i-1 ∧ i-1 < ell → ∀ j k, angle i j ≠ angle (i-1) k)
    (hnext : 0 < i+1 ∧ i+1 < ell → ∀ j k, angle i j ≠ angle (i+1) k)
    (ha : ∀ j, waist i j ≠ 0) :
    let C : ℕ → ℝ := fun k => ∑ j : Fin (n i), ∑ l : Fin (n k),
      waist i j * waist k l * deriv (boundaryArticleKernel (4/5))
        (Real.Angle.toReal (angle i j)-Real.Angle.toReal (angle k l))
    (∑ j : Fin (n i), (waist i j)^2 * stackingForce ell n angle waist alpha i j) =
      -((if 0 < i-1 ∧ i-1 < ell then C (i-1) else 0)+
        (if 0 < i+1 ∧ i+1 < ell then C (i+1) else 0))/2 := by
  classical
  dsimp only
  let D : ℕ → Fin (n i) → ℝ := fun k j => ∑ l : Fin (n k),
    waist k l * deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (angle i j)-Real.Angle.toReal (angle k l))
  let S : Fin (n i) → ℝ := fun j => ∑ k ∈ Finset.univ.erase j,
    waist i k * deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (angle i j)-Real.Angle.toReal (angle i k))
  have he (j : Fin (n i)) : (waist i j)^2 * stackingForce ell n angle waist alpha i j =
      waist i j * S j - (waist i j *
        (if 0 < i-1 ∧ i-1 < ell then D (i-1) j else 0) + waist i j *
        (if 0 < i+1 ∧ i+1 < ell then D (i+1) j else 0))/2 := by
    rw [stackingForce_eq_kernel ell n angle waist alpha i j hi
      (fun k hk he => hk (hinj he).symm) (fun h => hprev h j) (fun h => hnext h j)]
    dsimp [S,D]
    field_simp [ha j]
    <;> ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  have hz : ∑ j : Fin (n i), waist i j * S j = 0 :=
    stacking_same_erased_interaction_sum_zero (angle i) (waist i)
  rw [hz,zero_sub,← Finset.sum_div,Finset.sum_add_distrib]
  by_cases hp : 0 < i-1 ∧ i-1 < ell <;>
    by_cases hn : 0 < i+1 ∧ i+1 < ell <;>
    simp only [hp,hn,and_true,true_and,and_false,false_and,ite_true,ite_false,mul_zero,Finset.sum_const_zero,zero_add,add_zero,
      D,Finset.mul_sum,mul_assoc] <;> ring

/-- Source axial weighted force identity for the ACTUAL stacking forces,
valid for every separated configuration with nonzero waists. -/
theorem stacking_weighted_force_sum_zero (ell : ℕ) (n : ℕ → ℕ)
    (angle : (i : ℕ) → Fin (n i) → Real.Angle)
    (waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (hinj : ∀ i, 0 < i ∧ i < ell → Function.Injective (angle i))
    (hprev : ∀ i, 0 < i ∧ i < ell → 0 < i-1 ∧ i-1 < ell →
      ∀ j k, angle i j ≠ angle (i-1) k)
    (hnext : ∀ i, 0 < i ∧ i < ell → 0 < i+1 ∧ i+1 < ell →
      ∀ j k, angle i j ≠ angle (i+1) k)
    (ha : ∀ i, 0 < i ∧ i < ell → ∀ j, waist i j ≠ 0) :
    (∑ i ∈ Finset.Ico 1 ell, ∑ j : Fin (n i),
      (waist i j)^2 * stackingForce ell n angle waist alpha i j) = 0 := by
  classical
  let C : ℕ → ℕ → ℝ := fun i k => ∑ j : Fin (n i), ∑ l : Fin (n k),
    waist i j * waist k l * deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (angle i j)-Real.Angle.toReal (angle k l))
  have hmem (k : ℕ) : k ∈ Finset.Ico 1 ell ↔ 0 < k ∧ k < ell := by
    simp only [Finset.mem_Ico]
    omega
  have hrow (i : ℕ) (hi : 0 < i ∧ i < ell) :
      (∑ j : Fin (n i), (waist i j)^2 * stackingForce ell n angle waist alpha i j) =
      -(∑ k ∈ Finset.Ico 1 ell, if i+1=k ∨ k+1=i then C i k else 0)/2 := by
    have hf := stacking_interface_weighted_force_sum ell n angle waist alpha i hi
      (hinj i hi) (hprev i hi) (hnext i hi) (ha i hi)
    have hr := stacking_adjacent_row_sum (Finset.Ico 1 ell) (C i) i hi.1
    simp only [hmem] at hr
    rw [hr]
    exact hf
  calc
    _ = ∑ i ∈ Finset.Ico 1 ell,
        -(∑ k ∈ Finset.Ico 1 ell, if i+1=k ∨ k+1=i then C i k else 0)/2 := by
      exact Finset.sum_congr rfl (fun i hi => hrow i ((hmem i).mp hi))
    _ = -(∑ i ∈ Finset.Ico 1 ell, ∑ k ∈ Finset.Ico 1 ell,
        if i+1=k ∨ k+1=i then C i k else 0)/2 := by
      rw [← Finset.sum_div,Finset.sum_neg_distrib]
    _ = 0 := by
      have hz := stacking_adjacent_interaction_sum_zero (Finset.Ico 1 ell) n angle waist
      change (∑ i ∈ Finset.Ico 1 ell, ∑ k ∈ Finset.Ico 1 ell,
        if i+1=k ∨ k+1=i then C i k else 0) = 0 at hz
      rw [hz]
      norm_num

end SteklovLean.Realization.Finite


