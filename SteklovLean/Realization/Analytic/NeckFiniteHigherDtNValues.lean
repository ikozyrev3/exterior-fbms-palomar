module

public import SteklovLean.Realization.Analytic.NeckFiniteHigherNormalTrace
public import SteklovLean.Realization.Analytic.NeckFiniteHigherRadialIdentification
public import SteklovLean.Realization.Analytic.NeckHigherNormalTrace

@[expose] public section

/-! # Exact small error of the genuine C¹,alpha higher normal trace -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_cd2d8784_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem finiteHigherNormalTraceCLM_eq_outgoing {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α)
    (hf : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) = 0)
    (hg : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) g.val.1 sine (n.val : ℤ) = 0)
    (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    values (finiteHigherNormalTraceCLM hS hα0 hα1 right (f,g)).val.1 θ =
      higherOutgoingNormalTrace (lt_of_lt_of_le zero_lt_one hS) f g right θ := by
  have hd := finiteHigherPoissonAssembly_radial_value hS hα0 hα1 f g hf hg
    (cylinderEndpoint (lt_of_lt_of_le zero_lt_one hS) right) θ
  rw [finiteHigherNormalTraceCLM_derivWithin,
    neckC2HolderJet_radial_derivWithin (lt_of_lt_of_le zero_lt_one hS)]
  exact congrArg (fun c : ℝ => (if right then 1 else -1)*c) hd

theorem finiteHigherNormalTraceCLM_error_value {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α)
    (hf : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) f.val.1 sine (n.val : ℤ) = 0)
    (hg : ∀ (sine : Bool) (n : Fin 2), angularMoment (2 * Real.pi) g.val.1 sine (n.val : ℤ) = 0)
    (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    values (finiteHigherNormalTraceCLM hS hα0 hα1 right (f,g)).val.1 θ -
      (higherPrincipalBoundaryFamily (if right then g else f) false θ +
        higherPrincipalBoundaryFamily (if right then g else f) true θ) =
      values (higherDirichletErrorCLM hS α hα1.le right (f,g)).val.1 θ := by
  rw [finiteHigherNormalTraceCLM_eq_outgoing hS hα0 hα1 f g hf hg]
  exact higherOutgoingNormalTrace_error_eq_operator hS hα0 hα1.le f g right θ

end Steklov.Realization.Analytic.Neck
