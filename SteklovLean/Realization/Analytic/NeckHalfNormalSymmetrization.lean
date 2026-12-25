module

public import SteklovLean.Realization.Analytic.NeckAngularNeumannProjection
public import SteklovLean.Realization.Analytic.NeckCircleC1NeumannProjection
public import SteklovLean.Realization.Analytic.NeckHalfC1NormalTrace

@[expose] public section

/-! Genuine normal traces commute with angular Neumann symmetrization. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def neckAngularInvariantProjectionCLM {S : ℝ} (hS : 0≤S) (α : ℝ≥0) :
    NeckC2HolderJet hS α →L[ℝ] neckAngularInvariantJetSubmodule hS α :=
  (neckAngularNeumannProjectionCLM hS α).codRestrict (neckAngularInvariantJetSubmodule hS α)
    (fun U => (mem_neckAngularInvariantJetSubmodule_iff hS α _).mpr
      (neckAngularNeumannProjectionCLM_invariant hS α U))

theorem norm_neckAngularInvariantProjectionCLM_apply_le {S : ℝ} (hS : 0≤S) (α : ℝ≥0)
    (U : NeckC2HolderJet hS α) : ‖neckAngularInvariantProjectionCLM hS α U‖≤‖U‖ :=
  norm_neckAngularNeumannProjectionCLM_apply_le hS α U

theorem neckC2NormalTraceCLM_angularReflection {S : ℝ} (hS : 0<S) (α : ℝ≥0) (right : Bool)
    (U : NeckC2HolderJet hS.le α) :
    neckC2NormalTraceCLM hS α right (neckC2AngularReflectionCLM hS.le α U)=
      circleC1NeckReflectionCLM α (neckC2NormalTraceCLM hS α right U) := by
  apply circleC1Jet_ext_value
  intro θ
  cases right <;> rfl

theorem neckC2NormalTraceCLM_neumannProjection {S : ℝ} (hS : 0<S) (α : ℝ≥0) (right : Bool)
    (U : NeckC2HolderJet hS.le α) :
    neckC2NormalTraceCLM hS α right (neckAngularNeumannProjectionCLM hS.le α U)=
      (circleC1NeumannProjectionCLM α (neckC2NormalTraceCLM hS α right U)).val :=
  involutionAverageCLM_commute (neckC2NormalTraceCLM hS α right)
    (neckC2AngularReflectionCLM hS.le α) (circleC1NeckReflectionCLM α)
    (neckC2NormalTraceCLM_angularReflection hS α right) U

theorem neckHalfC1NormalTraceCLM_eq_restriction {S : ℝ} (hS : 0<S) (α : ℝ≥0) (right : Bool)
    (U : neckAngularInvariantJetSubmodule hS.le α) :
    (neckHalfC1NormalTraceCLM hS α right U).val=
      halfCircleC1RestrictionCLM α (neckC2NormalTraceCLM hS α right U.val) := by
  cases right
  · change -(halfCircleC1RestrictionCLM α (neckC2RadialTraceCLM hS.le α (cylinderEndpoint hS false) U.val))=
      halfCircleC1RestrictionCLM α (-(neckC2RadialTraceCLM hS.le α (cylinderEndpoint hS false) U.val))
    exact ((halfCircleC1RestrictionCLM α).map_neg _).symm
  · rfl

set_option maxHeartbeats 800000 in
theorem neckHalfC1NormalTraceCLM_neumannProjection {S : ℝ} (hS : 0<S) (α : ℝ≥0) (right : Bool) :
    (neckHalfC1NormalTraceCLM hS α right).comp (neckAngularInvariantProjectionCLM hS.le α)=
      (circleC1HalfNeumannRestrictionCLM α).comp (neckC2NormalTraceCLM hS α right) := by
  apply ContinuousLinearMap.ext
  intro U
  apply Subtype.ext
  change (neckHalfC1NormalTraceCLM hS α right (neckAngularInvariantProjectionCLM hS.le α U)).val=_
  rw [neckHalfC1NormalTraceCLM_eq_restriction]
  change halfCircleC1RestrictionCLM α
    (neckC2NormalTraceCLM hS α right (neckAngularNeumannProjectionCLM hS.le α U))=_
  rw [neckC2NormalTraceCLM_neumannProjection]
  rfl

end Steklov.Realization.Analytic.Neck
