module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Ext
public import SteklovLean.Realization.Analytic.NeckNonconstantAbsDerivative
public import SteklovLean.Realization.Analytic.NeckNonconstantCompatibleNormalTrace

@[expose] public section

/-! # Full genuine nonconstant DtN equals |frequency| plus its small bounded error -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

def nonconstantPrincipalEndCLM {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] CircleC1Jet α :=
  (nonconstantAbsDerivativeCLM hα0 hα1).comp
    (if right then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _)

theorem nonconstantPrincipalEndCLM_apply {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (right : Bool) (p : CircleC2Jet α × CircleC2Jet α) :
    nonconstantPrincipalEndCLM hα0 hα1 right p = nonconstantAbsDerivativeCLM hα0 hα1 (if right then p.2 else p.1) := by
  cases right <;> rfl

theorem nonconstantNormalTraceCLM_eq_principal_add_error (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) :
    nonconstantNormalTraceCLM χ hS hα0 hα1 right =
      nonconstantPrincipalEndCLM hα0 hα1 right+nonconstantDirichletErrorCLM χ hS α hα1.le right := by
  apply ContinuousLinearMap.ext
  intro p
  apply circleC1Jet_ext_value
  intro θ
  have he := nonconstantNormalTraceCLM_error_value χ hS hα0 hα1 p.1 p.2 right θ
  have hp := nonconstantAbsDerivativeCLM_value hα0 hα1 (if right then p.2 else p.1) θ
  have hpp := congrArg (fun u : CircleC1Jet α => values u.val.1 θ) (nonconstantPrincipalEndCLM_apply hα0 hα1 right p)
  have hps := hpp.trans hp
  change values (nonconstantNormalTraceCLM χ hS hα0 hα1 right p).val.1 θ =
    values (nonconstantPrincipalEndCLM hα0 hα1 right p).val.1 θ+
      values (nonconstantDirichletErrorCLM χ hS α hα1.le right p).val.1 θ
  linarith


end Steklov.Realization.Analytic.Neck
