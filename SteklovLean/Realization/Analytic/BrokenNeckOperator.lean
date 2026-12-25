module

public import SteklovLean.Realization.Analytic.BrokenNeckCarriers
public import SteklovLean.Realization.Analytic.Interface.ForceProfileCutoff

@[expose] public section

/-! The actual Jacobi-minus-core-source block on finite full/half neck products. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

variable {Full Half : Type*} [Fintype Full] [Fintype Half]


def articleBrokenHalfNeckJacobiCLM
    (S : ℝ) (hS : 0 < S) (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) :
    ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] ArticleBrokenHalfNeckSource S α :=
  (halfNeckSourceRestrictionCLM S α).comp
    ((neckClosedC2JacobiCLM hS.le hα1).comp
      (ArticleBrokenHalfNeckHeight hS.le α).subtypeL)


section
variable (χ : Interface.ForceProfileCutoff)
variable (Sfull : Full → ℝ) (hSfull : ∀ e, 0 < Sfull e)
variable (Shalf : Half → ℝ) (hShalf : ∀ e, 0 < Shalf e)
variable (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1)


end
end Steklov.Realization.Analytic.Neck


