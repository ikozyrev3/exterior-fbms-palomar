module

public import SteklovLean.Realization.Analytic.Holder.CutoffRestrictionNorm

@[expose] public section

/-! Ordinary supremum-plus-Holder norms on arbitrary metric subdomains. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X]

def classicalRestrictionNorm {α : ℝ≥0} (D : Set X) (f : Source X α) : ℝ :=
  ‖values (sourceRestriction D f)‖+(nnHolderNorm α (values (sourceRestriction D f)) : ℝ)


theorem classicalRestrictionNorm_le_twice {α : ℝ≥0} (D : Set X) (f : Source X α) :
    classicalRestrictionNorm D f≤2*‖sourceRestriction D f‖ :=
  sum_nnHolderNorm_le_two_norm_source _

end Steklov.Realization.Analytic.Holder
