module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonBoundaryRate
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHeightSemigroup

@[expose] public section

/-! # Same-exponent height Hölder estimates for the actual closed Poisson continuation -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_1e7facc8_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def poissonHeightHolderConstant (α : ℝ≥0) : ℝ := max (poissonHolderBoundaryConstant α) 4

theorem poissonHeightHolderConstant_nonneg (α : ℝ≥0) : 0 ≤ poissonHeightHolderConstant α :=
  (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_right _ _)

theorem norm_sourceToContinuous_le {α : ℝ≥0} (q : Source (AddCircle (2 * Real.pi)) α) :
    ‖sourceToContinuousCLM α q‖ ≤ ‖q‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg q)).mpr
  intro θ
  exact abs_values_le_norm q θ

theorem norm_halfCylinderPoisson_source_boundary_rate {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) (t : Ici (0 : ℝ)) :
    ‖(halfCylinderPoisson (sourceToContinuousCLM α q)).curry t - sourceToContinuousCLM α q‖ ≤
      poissonHeightHolderConstant α * ‖q‖ * t.val^(α : ℝ) := by
  by_cases ht : t.val = 0
  · have he : t = ⟨0, by simp⟩ := Subtype.ext ht
    rw [he]
    have hz : (halfCylinderPoisson (sourceToContinuousCLM α q)).curry ⟨0, by simp⟩ =
        sourceToContinuousCLM α q := by ext θ; exact halfCylinderPoisson_boundary _ θ
    rw [hz, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (poissonHeightHolderConstant_nonneg α) (norm_nonneg q)) (by positivity)
  · have htpos : 0 < t.val := lt_of_le_of_ne t.property (Ne.symm ht)
    have he := Real.add_one_le_exp (-t.val)
    have hscale : 1-Real.exp (-t.val) ≤ t.val := by linarith
    by_cases hr : (1 : ℝ)/2 ≤ Real.exp (-t.val)
    · change ‖circlePoissonFamily (Real.exp (-t.val)) (sourceToContinuousCLM α q) - sourceToContinuousCLM α q‖ ≤ _
      apply (norm_circlePoisson_source_boundary_error_le hα1 hr
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos htpos)) q).trans
      have hp := Real.rpow_le_rpow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hscale α.property
      apply (mul_le_mul_of_nonneg_left hp
        (mul_nonneg (poissonHolderBoundaryConstant_nonneg hα1) (norm_nonneg q))).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg q)) (by positivity)
    · have htlarge : (1 : ℝ)/2 ≤ t.val := by linarith [lt_of_not_ge hr]
      have hp : (1 : ℝ)/2 ≤ t.val^(α : ℝ) := by
        have h1 : (1 : ℝ)/2 ≤ ((1 : ℝ)/2)^(α : ℝ) := by
          simpa only [Real.rpow_one] using!
            Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (1 : ℝ)/2)
              (by norm_num : (1 : ℝ)/2 ≤ 1) hα1.le
        exact h1.trans (Real.rpow_le_rpow (by norm_num) htlarge α.property)
      have hb : ‖(halfCylinderPoisson (sourceToContinuousCLM α q)).curry t - sourceToContinuousCLM α q‖ ≤ 2*‖q‖ := by
        apply (norm_sub_le _ _).trans
        have hcontract := norm_circlePoissonFamily_apply_le (Real.exp (-t.val)) (sourceToContinuousCLM α q)
        change ‖circlePoissonFamily (Real.exp (-t.val)) (sourceToContinuousCLM α q)‖ + ‖sourceToContinuousCLM α q‖ ≤ _
        linarith [norm_sourceToContinuous_le q]
      apply hb.trans
      have hc : 4 ≤ poissonHeightHolderConstant α := le_max_right _ _
      have h := mul_le_mul_of_nonneg_left hp (norm_nonneg q)
      have h' := mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg q) (by positivity : 0 ≤ t.val^(α : ℝ)))
      nlinarith

theorem norm_halfCylinderPoisson_source_height_holder {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    (q : Source (AddCircle (2 * Real.pi)) α) (s t : Ici (0 : ℝ)) :
    ‖(halfCylinderPoisson (sourceToContinuousCLM α q)).curry t -
      (halfCylinderPoisson (sourceToContinuousCLM α q)).curry s‖ ≤
        poissonHeightHolderConstant α * ‖q‖ * |t.val-s.val|^(α : ℝ) :=
  (norm_halfCylinderPoisson_height_separation_le _ s t).trans
    (norm_halfCylinderPoisson_source_boundary_rate hα1 q ⟨|t.val-s.val|, by exact abs_nonneg (t.val-s.val)⟩)

end Steklov.Realization.Analytic.Holder
