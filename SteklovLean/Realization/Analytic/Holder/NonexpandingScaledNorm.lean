module

public import SteklovLean.Realization.Analytic.Holder.NonexpandingPullbackComponents
public import SteklovLean.Realization.Analytic.Holder.SourceExtension

@[expose] public section

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem nonexpandingSourcePullback_scaled_norm_le {α : ℝ≥0} (φ : C(X,Y))
    (hφ : LipschitzWith 1 φ) (q : Source Y α) {s : ℝ} (hs : 0≤s) :
    sourceScaledHolderNorm s (nonexpandingSourcePullback φ hφ q)≤sourceScaledHolderNorm s q := by
  rw [sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq]
  exact add_le_add (norm_values_nonexpandingSourcePullback_le φ hφ q)
    (mul_le_mul_of_nonneg_left (norm_quotient_nonexpandingSourcePullback_le φ hφ q)
      (Real.rpow_nonneg hs _))

end Steklov.Realization.Analytic.Holder
