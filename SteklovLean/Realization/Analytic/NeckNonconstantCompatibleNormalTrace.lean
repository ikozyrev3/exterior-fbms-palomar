module

public import SteklovLean.Realization.Analytic.NeckC2NormalTrace
public import SteklovLean.Realization.Analytic.NeckNonconstantCompatibleOperator

@[expose] public section

/-! # Genuine C¹,alpha normal traces of the full compatible nonconstant solution -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_989b9fb9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def nonconstantNormalTraceCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (right : Bool) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] CircleC1Jet α :=
  (neckC2NormalTraceCLM (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) α right).comp
    (nonconstantCompatibleCLM χ hS hα0 hα1)


theorem nonconstantNormalTraceCLM_eq_outgoing (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α) (right : Bool)
    (θ : AddCircle (2 * Real.pi)) :
    values (nonconstantNormalTraceCLM χ hS hα0 hα1 right (f,g)).val.1 θ =
      nonconstantOutgoingNormalTrace χ (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) f g right θ := by
  rw [nonconstantOutgoingNormalTrace_eq_derivWithin χ (firstDNThreshold_one_le.trans hS) hα0 hα1.le]
  change values (neckC2NormalTraceCLM (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) α right
    (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g))).val.1 θ = _
  rw [neckC2NormalTraceCLM_derivWithin]
  have he : neckRadialExtension (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
      (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1 θ =
      (fun x => continuedCylinderMap (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
        (nonconstantDirichletHeight χ S f g) x θ) := by
    funext x
    exact nonconstantCompatibleCLM_value χ hS hα0 hα1 f g (Set.projIcc (-S) S (by have hh := firstDNThreshold_one_le.trans hS; linarith) x,θ)
  rw [he]
  cases right <;> rfl

theorem nonconstantNormalTraceCLM_error_value (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α) (right : Bool)
    (θ : AddCircle (2 * Real.pi)) :
    values (nonconstantNormalTraceCLM χ hS hα0 hα1 right (f,g)).val.1 θ - nonconstantPrincipalBoundaryValue (if right then g else f) θ =
      values (nonconstantDirichletErrorCLM χ hS α hα1.le right (f,g)).val.1 θ := by
  rw [nonconstantNormalTraceCLM_eq_outgoing χ hS hα0 hα1 f g right θ]
  exact nonconstantOutgoingNormalTrace_error_eq_operator χ hS hα0 hα1.le f g right θ

end Steklov.Realization.Analytic.Neck
