module

public import SteklovLean.Realization.Analytic.Holder.SourceExtension

@[expose] public section

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X]

theorem radius_mul_norm_source_le_scaled {α : ℝ≥0} {R s : ℝ}
    (hR : 0<R) (hRs : R≤s) (hs : s≤1) (q : Source X α) :
    R^(α : ℝ)*‖q‖≤sourceScaledHolderNorm s q := by
  have hRp : 0≤R^(α : ℝ) := Real.rpow_nonneg hR.le _
  have hR1 : R^(α : ℝ)≤1 := Real.rpow_le_one hR.le (hRs.trans hs) α.property
  have hcomp : R^(α : ℝ)≤s^(α : ℝ) := Real.rpow_le_rpow hR.le hRs α.property
  rw [norm_source_eq,mul_max_of_nonneg _ _ hRp,sourceScaledHolderNorm_eq]
  apply max_le
  · exact (mul_le_of_le_one_left (norm_nonneg _) hR1).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (hR.le.trans hRs) _) (norm_nonneg _)))
  · exact (mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

theorem norm_source_le_of_scaled_bound {α : ℝ≥0} {R s B : ℝ}
    (hR : 0<R) (hRs : R≤s) (hs : s≤1) (q : Source X α)
    (hq : sourceScaledHolderNorm s q≤B) : ‖q‖≤B/R^(α : ℝ) := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).mpr
  rw [mul_comm]
  exact (radius_mul_norm_source_le_scaled hR hRs hs q).trans hq

end Steklov.Realization.Analytic.Holder
