module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Ext
public import SteklovLean.Realization.Analytic.NeckEvenCircleC2
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC1

@[expose] public section

/-! The precise closed even periodic C1 carrier and its injective half Neumann restriction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def circleC1ValueEvalCLM (α : ℝ≥0) (θ : AddCircle (2*Real.pi)) : CircleC1Jet α →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ θ).comp ((sourceToContinuousCLM α).comp ((ContinuousLinearMap.fst ℝ _ _).comp (circleC1JetSubmodule α).subtypeL))

def evenCircleC1Submodule (α : ℝ≥0) : Submodule ℝ (CircleC1Jet α) :=
  ⨅ θ : AddCircle (2*Real.pi),
    (circleC1ValueEvalCLM α ((Real.pi : AddCircle (2*Real.pi))-θ)-circleC1ValueEvalCLM α θ).ker

theorem mem_evenCircleC1Submodule_iff (α : ℝ≥0) (F : CircleC1Jet α) :
    F ∈ evenCircleC1Submodule α ↔ ∀ θ, values F.val.1 ((Real.pi : AddCircle (2*Real.pi))-θ) = values F.val.1 θ := by
  simp only [evenCircleC1Submodule,Submodule.mem_iInf,LinearMap.mem_ker]
  change (∀ θ, values F.val.1 ((Real.pi : AddCircle (2*Real.pi))-θ)-values F.val.1 θ = 0) ↔ _
  simp only [sub_eq_zero]


abbrev EvenCircleC1Jet (α : ℝ≥0) := evenCircleC1Submodule α
instance evenCircleC1NormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (EvenCircleC1Jet α) := Submodule.normedAddCommGroup _

theorem evenCircleC1_first_endpoint_zero {α : ℝ≥0} (F : EvenCircleC1Jet α) (right : Bool) :
    values F.val.val.2 ((halfAngleEndpoint right).val : AddCircle (2*Real.pi)) = 0 := by
  let a := (halfAngleEndpoint right).val
  have hF := (mem_evenCircleC1Submodule_iff α F.val).mp F.property
  have hf : (fun x : ℝ => values F.val.val.1 ((Real.pi-x : ℝ) : AddCircle (2*Real.pi))) =
      (fun x : ℝ => values F.val.val.1 (x : AddCircle (2*Real.pi))) := by
    funext x
    rw [AddCircle.coe_sub]
    exact hF _
  have hd := (circleC1Jet_hasDerivAt F.val (Real.pi-a)).comp a
    ((hasDerivAt_const a Real.pi).sub (hasDerivAt_id a))
  change HasDerivAt (fun x : ℝ => values F.val.val.1 ((Real.pi-x : ℝ) : AddCircle (2*Real.pi))) _ a at hd
  rw [hf] at hd
  have h := (circleC1Jet_hasDerivAt F.val a).unique hd
  have hs : ((Real.pi-a : ℝ) : AddCircle (2*Real.pi)) = (a : AddCircle (2*Real.pi)) := by
    rw [AddCircle.coe_sub]
    exact halfAngleEndpoint_circle_fixed right
  simp only [zero_sub,mul_neg_one,hs] at h
  linarith

def evenCircleC1RestrictionCLM (α : ℝ≥0) : EvenCircleC1Jet α →L[ℝ] HalfNeumannC1Jet α :=
  ((halfCircleC1RestrictionCLM α).domRestrict (evenCircleC1Submodule α)).codRestrict
    (halfNeumannC1Submodule α) (fun F => halfCircleC1Restriction_mem_neumann F.val (evenCircleC1_first_endpoint_zero F))

theorem norm_evenCircleC1RestrictionCLM_apply_le (α : ℝ≥0) (F : EvenCircleC1Jet α) :
    ‖evenCircleC1RestrictionCLM α F‖ ≤ ‖F‖ := norm_halfCircleC1RestrictionCLM_apply_le α F.val

theorem evenCircleC1RestrictionCLM_injective (α : ℝ≥0) : Function.Injective (evenCircleC1RestrictionCLM α) := by
  intro F G h
  apply Subtype.ext
  apply circleC1Jet_ext_value
  have he : sourceToContinuousCLM α F.val.val.1 = sourceToContinuousCLM α G.val.val.1 := circle_eq_of_half_values_and_reflection _ _
    ((mem_evenCircleC1Submodule_iff α F.val).mp F.property)
    ((mem_evenCircleC1Submodule_iff α G.val).mp G.property) (fun x => by
      exact congrArg (fun K : HalfNeumannC1Jet α => K.val.val.1 x) h)
  intro θ
  exact congrArg (fun K : C(AddCircle (2*Real.pi),ℝ) => K θ) he

end Steklov.Realization.Analytic.Neck
