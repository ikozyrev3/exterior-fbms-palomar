module

public import SteklovLean.Realization.Analytic.Holder.SourceExtension
public import SteklovLean.Realization.Analytic.Holder.SourceProduct

@[expose] public section

/-! The genuine scaled sum Holder norm is submultiplicative. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X]

theorem sourceProduct_quotient {α : ℝ≥0} (u v : Source X α) (p : OffDiagonal X) :
    quotient (sourceProduct u v) p=
      values u p.val.1*quotient v p+quotient u p*values v p.val.2 := by
  have hd : dist p.val.1 p.val.2^(α : ℝ)≠0 :=
    (Real.rpow_pos_of_pos (dist_pos.mpr p.property) _).ne'
  rw [quotient_eq,quotient_eq,quotient_eq,sourceProduct_values,sourceProduct_values]
  field_simp
  <;> ring

theorem norm_sourceProduct_quotient_le {α : ℝ≥0} (u v : Source X α) :
    ‖quotient (sourceProduct u v)‖≤‖values u‖*‖quotient v‖+‖quotient u‖*‖values v‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro p
  rw [Real.norm_eq_abs,sourceProduct_quotient]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul ((values u).norm_coe_le_norm _) ((quotient v).norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul ((quotient u).norm_coe_le_norm _) ((values v).norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)))

theorem sourceScaledHolderNorm_sourceProduct_le {α : ℝ≥0} {s : ℝ} (hs : 0≤s) (u v : Source X α) :
    sourceScaledHolderNorm s (sourceProduct u v)≤sourceScaledHolderNorm s u*sourceScaledHolderNorm s v := by
  have hv : ‖values (sourceProduct u v)‖≤‖values u‖*‖values v‖ := norm_mul_le _ _
  have hq := mul_le_mul_of_nonneg_left (norm_sourceProduct_quotient_le u v) (Real.rpow_nonneg hs (α : ℝ))
  rw [sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq,sourceScaledHolderNorm_eq]
  have htail : 0≤(s^(α : ℝ))^2*‖quotient u‖*‖quotient v‖ := by positivity
  nlinarith only [hv,hq,htail]

end Steklov.Realization.Analytic.Holder
