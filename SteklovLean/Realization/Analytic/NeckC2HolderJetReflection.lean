module

public import SteklovLean.Realization.Analytic.NeckC2HolderJet
public import SteklovLean.Realization.Analytic.NeckHolderPairReflection

@[expose] public section

/-! # Isometric reflection of full compatible neck C²,α jets with genuine derivative signs -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_fdc2d37f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Value, radial first, angular first, radial second, mixed, angular second.
Only radial first and mixed change sign under height reflection. -/
def neckC2ReflectionCLM (S : ℝ) (α : ℝ≥0) : NeckC2HolderAmbient S α →L[ℝ] NeckC2HolderAmbient S α :=
  let R := neckReflectionCLM S α
  R.prodMap ((-R).prodMap (R.prodMap (R.prodMap ((-R).prodMap R))))

@[simp] theorem neckC2ReflectionCLM_apply (S : ℝ) (α : ℝ≥0) (U : NeckC2HolderAmbient S α) :
    neckC2ReflectionCLM S α U =
      (neckReflectionCLM S α U.1,(-neckReflectionCLM S α U.2.1,
      (neckReflectionCLM S α U.2.2.1,(neckReflectionCLM S α U.2.2.2.1,
      (-neckReflectionCLM S α U.2.2.2.2.1,neckReflectionCLM S α U.2.2.2.2.2))))) := rfl

theorem norm_neckC2ReflectionCLM_apply (S : ℝ) (α : ℝ≥0) (U : NeckC2HolderAmbient S α) :
    ‖neckC2ReflectionCLM S α U‖ = ‖U‖ := by
  simp only [neckC2ReflectionCLM_apply, Prod.norm_def, norm_neg, norm_neckReflectionCLM_apply]

@[simp] theorem neckC2ReflectionCLM_involution (S : ℝ) (α : ℝ≥0) (U : NeckC2HolderAmbient S α) :
    neckC2ReflectionCLM S α (neckC2ReflectionCLM S α U) = U := by
  simp only [neckC2ReflectionCLM_apply, map_neg, neckReflectionCLM_involution, neg_neg]

/-- The exact chain-rule signs preserve every closed integral constraint. -/
theorem neckC2ReflectionCLM_mem {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (U : NeckC2HolderAmbient S α)
    (hU : U ∈ neckC2JetSubmodule hS α) :
    neckC2ReflectionCLM S α U ∈ neckC2JetSubmodule hS α := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := (mem_neckC2JetSubmodule_iff hS U).mp hU
  apply (mem_neckC2JetSubmodule_iff hS _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact neckRadialCompatible_reflection hS U.1 U.2.1 h0
  · have h := (neckRadialCompatibleSubmodule hS α).neg_mem
      (neckRadialCompatible_reflection hS U.2.1 U.2.2.2.1 h1)
    change (-neckReflectionCLM S α U.2.1, -(-neckReflectionCLM S α U.2.2.2.1)) ∈ _ at h
    simpa only [neg_neg] using! h
  · exact neckRadialCompatible_reflection hS U.2.2.1 U.2.2.2.2.1 h2
  · exact neckAngularCompatible_reflection S U.1 U.2.2.1 h3
  · exact (neckAngularCompatibleSubmodule S α).neg_mem
      (neckAngularCompatible_reflection S U.2.1 U.2.2.2.2.1 h4)
  · exact neckAngularCompatible_reflection S U.2.2.1 U.2.2.2.2.2 h5

def neckC2CompatibleReflectionCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    NeckC2HolderJet hS α →L[ℝ] NeckC2HolderJet hS α :=
  ((neckC2ReflectionCLM S α).domRestrict (neckC2JetSubmodule hS α)).codRestrict
    (neckC2JetSubmodule hS α) (fun U => neckC2ReflectionCLM_mem hS U.val U.property)

@[simp] theorem neckC2CompatibleReflectionCLM_coe {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (U : NeckC2HolderJet hS α) :
    (neckC2CompatibleReflectionCLM hS α U).val = neckC2ReflectionCLM S α U.val := rfl

theorem norm_neckC2CompatibleReflectionCLM_apply {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (U : NeckC2HolderJet hS α) : ‖neckC2CompatibleReflectionCLM hS α U‖ = ‖U‖ :=
  norm_neckC2ReflectionCLM_apply S α U.val

@[simp] theorem neckC2CompatibleReflectionCLM_involution {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0)
    (U : NeckC2HolderJet hS α) :
    neckC2CompatibleReflectionCLM hS α (neckC2CompatibleReflectionCLM hS α U) = U := by
  apply Subtype.ext
  exact neckC2ReflectionCLM_involution S α U.val


end Steklov.Realization.Analytic.Neck
