module

public import SteklovLean.Realization.Analytic.Holder.InvolutionAverage
public import SteklovLean.Realization.Analytic.NeckC2AngularReflection

@[expose] public section

/-! Contractive genuine angular Neumann symmetrization, with the exact reflected source equation. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def neckAngularEvenSourceCLM (S : ℝ) (α : ℝ≥0) : AngularSource S α →L[ℝ] AngularSource S α :=
  involutionAverageCLM (neckAngularReflectionCLM S α)

def neckAngularNeumannProjectionCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    NeckC2HolderJet hS α →L[ℝ] NeckC2HolderJet hS α :=
  involutionAverageCLM (neckC2AngularReflectionCLM hS α)

theorem neckAngularNeumannProjectionCLM_invariant {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (U : NeckC2HolderJet hS α) :
    neckC2AngularReflectionCLM hS α (neckAngularNeumannProjectionCLM hS α U) =
      neckAngularNeumannProjectionCLM hS α U :=
  involutionAverageCLM_invariant _ (neckC2AngularReflectionCLM_involution hS α) U


theorem norm_neckAngularNeumannProjectionCLM_apply_le {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (U : NeckC2HolderJet hS α) : ‖neckAngularNeumannProjectionCLM hS α U‖ ≤ ‖U‖ :=
  norm_involutionAverageCLM_apply_le _ (norm_neckC2AngularReflectionCLM_apply hS α) U

theorem neckAngularNeumannProjectionCLM_side_derivative {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (U : NeckC2HolderJet hS α) (s : Icc (-S) S) (right : Bool) :
    HasDerivAt (fun θ : ℝ => values (neckAngularNeumannProjectionCLM hS α U).val.1
      (s,(θ : AddCircle (2*Real.pi)))) 0 (neckNeumannSideAngle right) :=
  angularInvariantJet_side_hasDerivAt_zero hS _ (neckAngularNeumannProjectionCLM_invariant hS α U) s right

theorem neckAngularNeumannProjectionCLM_jacobi {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (U : NeckC2HolderJet hS α) :
    neckClosedC2JacobiCLM hS hα1 (neckAngularNeumannProjectionCLM hS α U) =
      neckAngularEvenSourceCLM S α (neckClosedC2JacobiCLM hS hα1 U) :=
  involutionAverageCLM_commute _ _ _ (neckClosedC2JacobiCLM_angularReflection hS hα1) U


end Steklov.Realization.Analytic.Neck
