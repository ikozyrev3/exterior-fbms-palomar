module

public import SteklovLean.Realization.Analytic.Holder.Source

@[expose] public section

/-! Genuine pointwise multiplication in the complete bounded Hölder source carrier. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X]

def sourceProduct {α : ℝ≥0} (u v : Source X α) : Source X α :=
  ofBounded (values u * values v) (2 * ‖u‖ * ‖v‖) (by
    intro x y
    have hu := values_holder_bound u x y
    have hv := values_holder_bound v x y
    have h0 := abs_values_le_norm u x
    have h1 := abs_values_le_norm v y
    change |values u x * values v x - values u y * values v y| ≤ _
    have he : values u x * values v x - values u y * values v y =
        values u x * (values v x - values v y) + (values u x - values u y) * values v y := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hA := mul_le_mul h0 hv (abs_nonneg _) (norm_nonneg u)
    have hB := mul_le_mul hu h1 (abs_nonneg _) (by positivity : 0 ≤ ‖u‖ * dist x y ^ (α : ℝ))
    nlinarith only [hA,hB])

@[simp] theorem sourceProduct_values {α : ℝ≥0} (u v : Source X α) (x : X) :
    values (sourceProduct u v) x = values u x * values v x := rfl

theorem norm_sourceProduct_le {α : ℝ≥0} (u v : Source X α) :
    ‖sourceProduct u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  apply (norm_ofBounded_le _ (by positivity) _).trans
  apply max_le _ le_rfl
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ 2 * ‖u‖ * ‖v‖)).mpr
  intro x
  change |values u x * values v x| ≤ _
  rw [abs_mul]
  have h := mul_le_mul (abs_values_le_norm u x) (abs_values_le_norm v x) (abs_nonneg _) (norm_nonneg u)
  nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]


end Steklov.Realization.Analytic.Holder
