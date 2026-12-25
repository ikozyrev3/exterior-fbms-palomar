module

public import SteklovLean.Realization.Analytic.NeckNonconstantCompatibleOperator

@[expose] public section

/-! # Every compatible nonconstant solution with the original data is the constructed one -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_de328878_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem nonconstantCompatibleCLM_endpoint_of_zero_mean (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f g : CircleC2Jet α) (hf : circleMean (2 * Real.pi) f.val.1 = 0) (hg : circleMean (2 * Real.pi) g.val.1 = 0)
    (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    values (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1
      (cylinderEndpoint (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) right,θ) =
        if right then g.val.1 θ else f.val.1 θ := by
  rw [nonconstantCompatibleCLM_value χ hS hα0 hα1 f g]
  exact nonconstantDirichletHeight_endpoint_of_zero_mean χ (firstDNThreshold_one_lt.trans_le hS) hα1.le f g hf hg right θ


end Steklov.Realization.Analytic.Neck
