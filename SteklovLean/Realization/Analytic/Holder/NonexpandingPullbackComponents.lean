module

public import SteklovLean.Realization.Analytic.Holder.NonexpandingSourcePullback
public import SteklovLean.Realization.Analytic.Holder.QuotientHolderBound

@[expose] public section

/-! Separate sup and Holder seminorm contraction under a nonexpanding map. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {α : ℝ≥0}

theorem norm_values_nonexpandingSourcePullback_le (φ : C(X,Y)) (hφ : LipschitzWith 1 φ)
    (q : Source Y α) : ‖values (nonexpandingSourcePullback φ hφ q)‖≤‖values q‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro x
  exact (values q).norm_coe_le_norm (φ x)

theorem norm_quotient_nonexpandingSourcePullback_le (φ : C(X,Y)) (hφ : LipschitzWith 1 φ)
    (q : Source Y α) : ‖quotient (nonexpandingSourcePullback φ hφ q)‖≤‖quotient q‖ := by
  apply norm_quotient_le_of_holder_bound _ (norm_nonneg _)
  intro x y
  change |values q (φ x)-values q (φ y)|≤_
  apply (abs_values_sub_le_quotient_norm q (φ x) (φ y)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.rpow_le_rpow dist_nonneg _ α.coe_nonneg
  simpa only [NNReal.coe_one,one_mul] using! hφ.dist_le_mul x y

end Steklov.Realization.Analytic.Holder
