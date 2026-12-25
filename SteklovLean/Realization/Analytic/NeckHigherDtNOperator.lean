module

public import SteklovLean.Realization.Analytic.Holder.CircleHigherC2Carrier
public import SteklovLean.Realization.Analytic.NeckFiniteHigherDtNValues

@[expose] public section

/-! # Higher DtN as a C²,alpha-to-C¹,alpha operator with exponential error
The principal operator is identified with the original |frequency| Fourier
series. Its compatible C¹,alpha realization is constructed at a fixed
reference cylinder, after subtracting its already proved genuine error.
-/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_13ce8b7c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def higherCircleAbsDerivativeCLM {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    CircleHigherC2Jet α →L[ℝ] CircleC1Jet α :=
  (finiteHigherNormalTraceCLM (S := 1) (by norm_num) hα0 hα1 false -
    higherDirichletErrorCLM (S := 1) (by norm_num) α hα1.le false).comp
      ((circleHigherC2Submodule α).subtypeL.prod 0)

theorem higherCircleAbsDerivativeCLM_value {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f : CircleHigherC2Jet α) (θ : AddCircle (2 * Real.pi)) :
    values (higherCircleAbsDerivativeCLM hα0 hα1 f).val.1 θ =
      higherPrincipalBoundaryFamily f.val false θ + higherPrincipalBoundaryFamily f.val true θ := by
  have he := finiteHigherNormalTraceCLM_error_value (S := 1) (by norm_num) hα0 hα1 f.val 0
    f.property (show ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) (0 : CircleC2Jet α).val.1 sine (n.val : ℤ) = 0 from
      (0 : CircleHigherC2Jet α).property) false θ
  change values (finiteHigherNormalTraceCLM (S := 1) (by norm_num) hα0 hα1 false (f.val,0)).val.1 θ -
    values (higherDirichletErrorCLM (S := 1) (by norm_num) α hα1.le false (f.val,0)).val.1 θ = _
  change _ - (higherPrincipalBoundaryFamily f.val false θ + higherPrincipalBoundaryFamily f.val true θ) = _ at he
  linarith


end Steklov.Realization.Analytic.Neck
