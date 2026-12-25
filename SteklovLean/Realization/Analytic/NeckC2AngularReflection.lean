module

public import SteklovLean.Realization.Analytic.NeckAngularReflection
public import SteklovLean.Realization.Analytic.NeckC2HolderJetDerivatives
public import SteklovLean.Realization.Analytic.NeckClosedC2JacobiOperator

@[expose] public section

/-! Isometric angular reflection of actual compatible C2 jets and genuine side Neumann identities. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def neckC2AngularReflectionAmbient (S : ℝ) (α : ℝ≥0) : NeckC2HolderAmbient S α →L[ℝ] NeckC2HolderAmbient S α :=
  let R := neckAngularReflectionCLM S α
  R.prodMap (R.prodMap ((-R).prodMap (R.prodMap ((-R).prodMap R))))

theorem neckC2AngularReflectionAmbient_apply (S : ℝ) (α : ℝ≥0) (U : NeckC2HolderAmbient S α) :
    neckC2AngularReflectionAmbient S α U =
      (neckAngularReflectionCLM S α U.1,neckAngularReflectionCLM S α U.2.1,
        -(neckAngularReflectionCLM S α U.2.2.1),neckAngularReflectionCLM S α U.2.2.2.1,
        -(neckAngularReflectionCLM S α U.2.2.2.2.1),neckAngularReflectionCLM S α U.2.2.2.2.2) := rfl

theorem norm_neckC2AngularReflectionAmbient_apply (S : ℝ) (α : ℝ≥0) (U : NeckC2HolderAmbient S α) :
    ‖neckC2AngularReflectionAmbient S α U‖ = ‖U‖ := by
  change max ‖neckAngularReflectionCLM S α U.1‖
    (max ‖neckAngularReflectionCLM S α U.2.1‖
      (max ‖-(neckAngularReflectionCLM S α U.2.2.1)‖
        (max ‖neckAngularReflectionCLM S α U.2.2.2.1‖
          (max ‖-(neckAngularReflectionCLM S α U.2.2.2.2.1)‖ ‖neckAngularReflectionCLM S α U.2.2.2.2.2‖)))) = _
  simp only [norm_neg,norm_neckAngularReflectionCLM_apply,Prod.norm_def]

theorem neckC2AngularReflectionAmbient_mem {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (U : NeckC2HolderAmbient S α) (hU : U ∈ neckC2JetSubmodule hS α) :
    neckC2AngularReflectionAmbient S α U ∈ neckC2JetSubmodule hS α := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := (mem_neckC2JetSubmodule_iff hS U).mp hU
  rw [neckC2AngularReflectionAmbient_apply]
  apply (mem_neckC2JetSubmodule_iff hS _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact neckRadialCompatible_angularReflection hS _ _ h0
  · exact neckRadialCompatible_angularReflection hS _ _ h1
  · exact (neckRadialCompatibleSubmodule hS α).neg_mem (neckRadialCompatible_angularReflection hS _ _ h2)
  · exact neckAngularCompatible_angularReflection S _ _ h3
  · exact neckAngularCompatible_angularReflection S _ _ h4
  · have h := (neckAngularCompatibleSubmodule S α).neg_mem (neckAngularCompatible_angularReflection S _ _ h5)
    change (-(neckAngularReflectionCLM S α U.2.2.1),-(-(neckAngularReflectionCLM S α U.2.2.2.2.2))) ∈ _ at h
    simpa only [neg_neg] using! h

def neckC2AngularReflectionCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    NeckC2HolderJet hS α →L[ℝ] NeckC2HolderJet hS α :=
  ((neckC2AngularReflectionAmbient S α).domRestrict (neckC2JetSubmodule hS α)).codRestrict
    (neckC2JetSubmodule hS α) (fun U => neckC2AngularReflectionAmbient_mem hS U.val U.property)


theorem neckC2AngularReflectionCLM_involution {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (U : NeckC2HolderJet hS α) :
    neckC2AngularReflectionCLM hS α (neckC2AngularReflectionCLM hS α U) = U := by
  apply Subtype.ext
  change neckC2AngularReflectionAmbient S α (neckC2AngularReflectionAmbient S α U.val) = U.val
  simp only [neckC2AngularReflectionAmbient_apply,map_neg,neckAngularReflectionCLM_involution,neg_neg]

theorem norm_neckC2AngularReflectionCLM_apply {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (U : NeckC2HolderJet hS α) : ‖neckC2AngularReflectionCLM hS α U‖ = ‖U‖ :=
  norm_neckC2AngularReflectionAmbient_apply S α U.val

theorem neckClosedC2JacobiCLM_angularReflection {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (U : NeckC2HolderJet hS α) :
    neckClosedC2JacobiCLM hS hα1 (neckC2AngularReflectionCLM hS α U) =
      neckAngularReflectionCLM S α (neckClosedC2JacobiCLM hS hα1 U) := by
  apply source_ext
  intro p
  rfl

def neckNeumannSideAngle (right : Bool) : ℝ := if right then Real.pi/2 else -(Real.pi/2)

theorem neckAngularReflectionPoint_side (S : ℝ) (s : Icc (-S) S) (right : Bool) :
    neckAngularReflectionPoint S (s,(neckNeumannSideAngle right : AddCircle (2*Real.pi))) =
      (s,(neckNeumannSideAngle right : AddCircle (2*Real.pi))) := by
  apply Prod.ext
  · rfl
  · change (Real.pi : AddCircle (2*Real.pi))-(neckNeumannSideAngle right : AddCircle (2*Real.pi)) = _
    rw [← AddCircle.coe_sub]
    cases right
    · change ((Real.pi-(-(Real.pi/2)) : ℝ) : AddCircle (2*Real.pi)) = _
      rw [show Real.pi-(-(Real.pi/2)) = -(Real.pi/2)+2*Real.pi by ring,AddCircle.coe_add_period]
      rfl
    · change ((Real.pi-Real.pi/2 : ℝ) : AddCircle (2*Real.pi)) = _
      rw [show Real.pi-Real.pi/2 = Real.pi/2 by ring]
      rfl

theorem angularInvariantJet_side_angular_value_zero {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (hU : neckC2AngularReflectionCLM hS α U = U)
    (s : Icc (-S) S) (right : Bool) :
    values U.val.2.2.1 (s,(neckNeumannSideAngle right : AddCircle (2*Real.pi))) = 0 := by
  have h := congrArg (fun V : NeckC2HolderJet hS α =>
    values V.val.2.2.1 (s,(neckNeumannSideAngle right : AddCircle (2*Real.pi)))) hU
  change -(values U.val.2.2.1 (neckAngularReflectionPoint S (s,(neckNeumannSideAngle right : AddCircle (2*Real.pi))))) = _ at h
  rw [neckAngularReflectionPoint_side] at h
  linarith

theorem angularInvariantJet_side_hasDerivAt_zero {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (hU : neckC2AngularReflectionCLM hS α U = U)
    (s : Icc (-S) S) (right : Bool) :
    HasDerivAt (fun θ : ℝ => values U.val.1 (s,(θ : AddCircle (2*Real.pi)))) 0 (neckNeumannSideAngle right) := by
  have h := neckC2HolderJet_angular_hasDerivAt U s (neckNeumannSideAngle right)
  rw [angularInvariantJet_side_angular_value_zero hS U hU s right] at h
  exact h

end Steklov.Realization.Analytic.Neck
