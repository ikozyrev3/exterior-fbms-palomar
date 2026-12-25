module

public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! Separate control of the actual value and Holder quotient components. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X] {α : ℝ≥0}

theorem abs_values_sub_le_quotient_norm (q : Source X α) (x y : X) :
    |values q x-values q y| ≤ ‖quotient q‖*dist x y^(α : ℝ) := by
  by_cases h : x=y
  · subst y
    simp only [sub_self,abs_zero]
    positivity
  · let p : OffDiagonal X := ⟨(x,y),h⟩
    have he := q.property p
    change quotient q p*dist x y^(α : ℝ) = values q x-values q y at he
    rw [← he,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (dist_pos.mpr h) _)]
    exact mul_le_mul_of_nonneg_right ((quotient q).norm_coe_le_norm p) (by positivity)

theorem norm_quotient_le_of_holder_bound (q : Source X α) {C : ℝ} (hC : 0≤C)
    (hh : ∀ x y, |values q x-values q y|≤C*dist x y^(α : ℝ)) : ‖quotient q‖≤C := by
  apply (BoundedContinuousFunction.norm_le hC).mpr
  intro p
  have hd := Real.rpow_pos_of_pos (dist_pos.mpr p.property) (α : ℝ)
  rw [Real.norm_eq_abs,quotient_eq,abs_div,abs_of_pos hd]
  exact (div_le_iff₀ hd).mpr (hh _ _)

theorem norm_source_le_of_value_holder_bounds (q : Source X α) {M C : ℝ}
    (hM : 0≤M) (hC : 0≤C) (hv : ∀ x, |values q x|≤M)
    (hh : ∀ x y, |values q x-values q y|≤C*dist x y^(α : ℝ)) : ‖q‖≤max M C := by
  rw [norm_source_eq]
  exact max_le_max ((BoundedContinuousFunction.norm_le hM).mpr hv) (norm_quotient_le_of_holder_bound q hC hh)

end Steklov.Realization.Analytic.Holder
