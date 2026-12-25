module

public import SteklovLean.Realization.Analytic.Holder.SourceExtension

@[expose] public section

/-! Elementary sum and unit-radius comparisons for the genuine scaled norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X]

theorem sourceScaledHolderNorm_add_le {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) (u v : Source X α) :
    sourceScaledHolderNorm R (u+v) ≤ sourceScaledHolderNorm R u+sourceScaledHolderNorm R v := by
  rw [sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq]
  change ‖values u+values v‖+R^(α : ℝ)*‖quotient u+quotient v‖ ≤ _
  have hv := norm_add_le (values u) (values v)
  have hq := mul_le_mul_of_nonneg_left (norm_add_le (quotient u) (quotient v)) (Real.rpow_nonneg hR (α : ℝ))
  nlinarith only [hv,hq]

theorem sourceScaledHolderNorm_le_two_norm {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (q : Source X α) : sourceScaledHolderNorm R q ≤ 2*‖q‖ := by
  have hp : R^(α : ℝ) ≤ 1 := Real.rpow_le_one hR hR1 α.property
  rw [sourceScaledHolderNorm_eq,norm_source_eq]
  have hq := mul_le_mul_of_nonneg_right hp (norm_nonneg (quotient q))
  nlinarith only [hq,le_max_left ‖values q‖ ‖quotient q‖,le_max_right ‖values q‖ ‖quotient q‖]

end Steklov.Realization.Analytic.Holder
