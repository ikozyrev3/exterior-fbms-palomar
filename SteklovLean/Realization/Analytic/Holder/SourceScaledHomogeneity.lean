module

public import SteklovLean.Realization.Analytic.Holder.SourceExtension

@[expose] public section

/-! Scalar homogeneity and value control in the genuine scaled Holder norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X]

theorem sourceScaledHolderNorm_smul {α : ℝ≥0} (s c : ℝ) (f : Source X α) :
    sourceScaledHolderNorm s (c • f)=|c| *sourceScaledHolderNorm s f := by
  rw [sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq]
  change ‖c • values f‖+s^(α : ℝ)*‖c • quotient f‖= _
  rw [norm_smul,norm_smul,Real.norm_eq_abs]
  ring

theorem norm_values_le_sourceScaledHolderNorm {α : ℝ≥0} {s : ℝ} (hs : 0≤s) (f : Source X α) :
    ‖values f‖≤sourceScaledHolderNorm s f := by
  rw [sourceScaledHolderNorm_eq]
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hs _) (norm_nonneg _))

theorem abs_values_le_sourceScaledHolderNorm {α : ℝ≥0} {s : ℝ} (hs : 0≤s) (f : Source X α) (x : X) :
    |values f x|≤sourceScaledHolderNorm s f :=
  ((values f).norm_coe_le_norm x).trans (norm_values_le_sourceScaledHolderNorm hs f)

end Steklov.Realization.Analytic.Holder
