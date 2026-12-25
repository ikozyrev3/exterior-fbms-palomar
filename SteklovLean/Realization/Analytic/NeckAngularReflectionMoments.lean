module

public import SteklovLean.Realization.Analytic.NeckAngularNeumannProjection
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection

@[expose] public section

/-! Actual Haar moment identities under the half-neck angular reflection. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder MeasureTheory
local instance localInstance_87a6d8ca_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def halfReflectedCircleMap (F : C(AddCircle (2*Real.pi),ℝ)) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => F ((Real.pi : AddCircle (2*Real.pi))-θ),by fun_prop⟩

theorem first_sine_moment_halfReflection (F : C(AddCircle (2*Real.pi),ℝ)) :
    continuousAngularMomentCLM true 1 (halfReflectedCircleMap F) = continuousAngularMomentCLM true 1 F := by
  have h := integral_sub_left_eq_self (fun θ : AddCircle (2*Real.pi) => circleSine (2*Real.pi) 1 θ*F θ)
    AddCircle.haarAddCircle (Real.pi : AddCircle (2*Real.pi))
  simp only [circleFirstSine_reflection] at h
  exact h

theorem first_cosine_moment_halfReflection (F : C(AddCircle (2*Real.pi),ℝ)) :
    continuousAngularMomentCLM false 1 (halfReflectedCircleMap F) = -(continuousAngularMomentCLM false 1 F) := by
  have h := integral_sub_left_eq_self (fun θ : AddCircle (2*Real.pi) => circleCosine (2*Real.pi) 1 θ*F θ)
    AddCircle.haarAddCircle (Real.pi : AddCircle (2*Real.pi))
  simp only [circleFirstCosine_reflection,neg_mul] at h
  rw [integral_neg] at h
  exact neg_eq_iff_eq_neg.mp h

theorem neckAngularNeumannProjectionCLM_first_sine_moment {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Set.Icc (-S) S) :
    continuousAngularMomentCLM true 1 (neckSourceAngularSliceCLM α t (neckAngularNeumannProjectionCLM hS α U).val.1) =
      continuousAngularMomentCLM true 1 (neckSourceAngularSliceCLM α t U.val.1) := by
  let F := neckSourceAngularSliceCLM α t U.val.1
  have he : neckSourceAngularSliceCLM α t (neckAngularNeumannProjectionCLM hS α U).val.1 =
      (1/2 : ℝ) • (F+halfReflectedCircleMap F) := by
    ext θ
    rfl
  rw [he,map_smul,map_add,first_sine_moment_halfReflection]
  change (1/2 : ℝ)*(continuousAngularMomentCLM true 1 F+continuousAngularMomentCLM true 1 F) = _
  ring

theorem neckAngularNeumannProjectionCLM_first_cosine_moment {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (U : NeckC2HolderJet hS α) (t : Set.Icc (-S) S) :
    continuousAngularMomentCLM false 1 (neckSourceAngularSliceCLM α t (neckAngularNeumannProjectionCLM hS α U).val.1) = 0 := by
  let F := neckSourceAngularSliceCLM α t U.val.1
  have he : neckSourceAngularSliceCLM α t (neckAngularNeumannProjectionCLM hS α U).val.1 =
      (1/2 : ℝ) • (F+halfReflectedCircleMap F) := by
    ext θ
    rfl
  rw [he,map_smul,map_add,first_cosine_moment_halfReflection]
  simp only [add_neg_cancel,smul_zero]

end Steklov.Realization.Analytic.Neck
