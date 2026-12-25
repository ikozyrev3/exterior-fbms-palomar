module

public import SteklovLean.Realization.Analytic.NeckHalfC2HeightTrace
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC1

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Interface
end Steklov.Realization.Analytic.Interface

@[expose] public section

/-! Actual radial and outward normal traces into the complete half C1 Neumann carrier. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

theorem angularInvariantJet_side_mixed_value_zero {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (hU : neckC2AngularReflectionCLM hS α U = U)
    (s : Icc (-S) S) (right : Bool) :
    values U.val.2.2.2.2.1 (s,(neckNeumannSideAngle right : AddCircle (2*Real.pi))) = 0 := by
  have h := congrArg (fun V : NeckC2HolderJet hS α =>
    values V.val.2.2.2.2.1 (s,(neckNeumannSideAngle right : AddCircle (2*Real.pi)))) hU
  change -(values U.val.2.2.2.2.1 (neckAngularReflectionPoint S (s,(neckNeumannSideAngle right : AddCircle (2*Real.pi))))) = _ at h
  rw [neckAngularReflectionPoint_side] at h
  linarith

def neckHalfC1RadialTraceCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (t : Icc (-S) S) :
    neckAngularInvariantJetSubmodule hS α →L[ℝ] HalfNeumannC1Jet α :=
  (((halfCircleC1RestrictionCLM α).comp (neckC2RadialTraceCLM hS α t)).domRestrict
    (neckAngularInvariantJetSubmodule hS α)).codRestrict (halfNeumannC1Submodule α) (fun U => by
      apply halfCircleC1Restriction_mem_neumann
      intro right
      have hR := (mem_neckAngularInvariantJetSubmodule_iff hS α U.val).mp U.property
      have h := angularInvariantJet_side_mixed_value_zero hS U.val hR t right
      cases right <;> exact h)

theorem neckHalfC1RadialTraceCLM_values {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (t : Icc (-S) S)
    (U : neckAngularInvariantJetSubmodule hS α) (x : NeckHalfAngle) :
    (neckHalfC1RadialTraceCLM hS α t U).val.val.1 x =
      values U.val.val.2.1 (t,(x.val : AddCircle (2*Real.pi))) := rfl

theorem norm_neckHalfC1RadialTraceCLM_apply_le {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (t : Icc (-S) S)
    (U : neckAngularInvariantJetSubmodule hS α) : ‖neckHalfC1RadialTraceCLM hS α t U‖ ≤ ‖U‖ :=
  (norm_halfCircleC1RestrictionCLM_apply_le α _).trans (norm_neckC2RadialTraceCLM_apply_le hS α t U.val)

def neckHalfC1NormalTraceCLM {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (right : Bool) :
    neckAngularInvariantJetSubmodule hS.le α →L[ℝ] HalfNeumannC1Jet α :=
  if right then neckHalfC1RadialTraceCLM hS.le α (cylinderEndpoint hS right)
  else -neckHalfC1RadialTraceCLM hS.le α (cylinderEndpoint hS right)

theorem norm_neckHalfC1NormalTraceCLM_apply_le {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (right : Bool)
    (U : neckAngularInvariantJetSubmodule hS.le α) : ‖neckHalfC1NormalTraceCLM hS α right U‖ ≤ ‖U‖ := by
  cases right <;> simpa only [neckHalfC1NormalTraceCLM,Bool.false_eq_true,ite_false,ite_true,neg_apply,norm_neg] using
    norm_neckHalfC1RadialTraceCLM_apply_le hS.le α (cylinderEndpoint hS _) U


end Steklov.Realization.Analytic.Neck
