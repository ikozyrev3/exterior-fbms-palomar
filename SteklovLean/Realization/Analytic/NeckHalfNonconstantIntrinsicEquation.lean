module

public import SteklovLean.Realization.Analytic.NeckHalfNonconstantEquation

@[expose] public section

/-! Exact source coefficient estimate and actual intrinsic half Jacobi equation. -/
noncomputable section
open Set
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

set_option maxHeartbeats 800000 in
theorem halfNonconstantFirstSourceCoefficient_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (f g : HalfNeumannC2Jet α) :
    |halfNonconstantFirstSourceCoefficient χ S f g|≤
      (8*Real.pi^2*halfNeumannC2ExtensionConstant)*(‖f‖+‖g‖)*Real.exp (-S) := by
  let F := (halfNeumannC2EvenExtensionCLM α f).val
  let G := (halfNeumannC2EvenExtensionCLM α g).val
  have h := nonconstantFirstSourceCoefficient_bound χ hS hα1 F G true
  change |nonconstantFirstSourceCoefficient χ S F G true/2|≤_
  rw [abs_div,show |(2 : ℝ)|=2 by norm_num]
  calc
    _ = (1/2 : ℝ)*|nonconstantFirstSourceCoefficient χ S F G true| := by ring
    _ ≤ (1/2 : ℝ)*(16*Real.pi^2*(‖F‖+‖G‖)*Real.exp (-S)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (8*Real.pi^2*Real.exp (-S))*(‖F‖+‖G‖) := by ring
    _ ≤ (8*Real.pi^2*Real.exp (-S))*(halfNeumannC2ExtensionConstant*‖f‖+
        halfNeumannC2ExtensionConstant*‖g‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_halfNeumannC2CircleExtension_le f)
        (norm_halfNeumannC2CircleExtension_le g)) (by positivity)
    _ = _ := by ring


end Steklov.Realization.Analytic.Neck
