module

public import SteklovLean.Realization.Analytic.Holder.SourceProduct

@[expose] public section

/-! Bounded multiplication by a fixed actual Holder function. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
variable {X : Type*} [MetricSpace X] {α : ℝ≥0}

def sourceProductLinear (u : Source X α) : Source X α →ₗ[ℝ] Source X α where
  toFun := sourceProduct u
  map_add' v w := by
    apply source_ext
    intro x
    change values u x*(values v x+values w x) = values u x*values v x+values u x*values w x
    ring
  map_smul' c v := by
    apply source_ext
    intro x
    change values u x*(c*values v x) = c*(values u x*values v x)
    ring

def sourceProductCLM (u : Source X α) : Source X α →L[ℝ] Source X α :=
  (sourceProductLinear u).mkContinuous (2*‖u‖) (norm_sourceProduct_le u)

@[simp] theorem sourceProductCLM_values (u v : Source X α) (x : X) :
    values (sourceProductCLM u v) x = values u x*values v x := rfl

theorem norm_sourceProductCLM_le (u : Source X α) : ‖sourceProductCLM u‖ ≤ 2*‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_sourceProduct_le u)

end Steklov.Realization.Analytic.Holder
