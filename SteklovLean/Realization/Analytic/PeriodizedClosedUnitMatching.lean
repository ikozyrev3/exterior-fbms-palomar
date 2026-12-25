module

public import SteklovLean.Realization.Analytic.CutoffHessianSupportBoundary

@[expose] public section

/-! The genuine all-hole periodized Hessian equals the original Poisson
Hessian throughout the CLOSED unit disk, including the matching circle. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_eed655c6_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holeFixedCutoffClosedHessian_zero_ge_two {R : ℝ} (hR : 0<R) (hR1 : R<1)
    {α : ℝ≥0} (f : CircleC2Jet α) (p : ℝ×ℝ) (hp : 2≤‖Complex.equivRealProdCLM.symm p‖) :
    holeFixedCutoffClosedHessian R f p=0 := by
  by_cases hlt : 2<‖Complex.equivRealProdCLM.symm p‖
  · exact holeFixedCutoffClosedHessian_zero_outside hR1 f p hlt
  · exact holeFixedCutoffClosedHessian_zero_boundary hR hR1 f p (le_antisymm (le_of_not_gt hlt) hp)


end Steklov.Realization.Analytic
