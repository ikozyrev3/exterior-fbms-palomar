module

public import SteklovLean.Realization.Analytic.Holder.CircleC2Ext
public import SteklovLean.Realization.Analytic.NeckC2AngularReflection
public import SteklovLean.Realization.Analytic.NeckHalfCircleOrbit
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC2

@[expose] public section

/-! The precise closed even periodic C2 carrier and its injective half Neumann restriction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def circleC2ValueEvalCLM (α : ℝ≥0) (θ : AddCircle (2*Real.pi)) : CircleC2Jet α →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ θ).comp ((ContinuousLinearMap.fst ℝ _ _).comp (circleC2JetSubmodule α).subtypeL)

def evenCircleC2Submodule (α : ℝ≥0) : Submodule ℝ (CircleC2Jet α) :=
  ⨅ θ : AddCircle (2*Real.pi),
    (circleC2ValueEvalCLM α ((Real.pi : AddCircle (2*Real.pi))-θ)-circleC2ValueEvalCLM α θ).ker

theorem mem_evenCircleC2Submodule_iff (α : ℝ≥0) (F : CircleC2Jet α) :
    F ∈ evenCircleC2Submodule α ↔ ∀ θ, F.val.1 ((Real.pi : AddCircle (2*Real.pi))-θ) = F.val.1 θ := by
  simp only [evenCircleC2Submodule,Submodule.mem_iInf,LinearMap.mem_ker]
  change (∀ θ, F.val.1 ((Real.pi : AddCircle (2*Real.pi))-θ)-F.val.1 θ = 0) ↔ _
  simp only [sub_eq_zero]


abbrev EvenCircleC2Jet (α : ℝ≥0) := evenCircleC2Submodule α
instance evenCircleC2NormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (EvenCircleC2Jet α) := Submodule.normedAddCommGroup _

theorem halfAngleEndpoint_circle_fixed (right : Bool) :
    (Real.pi : AddCircle (2*Real.pi))-((halfAngleEndpoint right).val : AddCircle (2*Real.pi)) =
      ((halfAngleEndpoint right).val : AddCircle (2*Real.pi)) := by
  let s : Icc (-(0 : ℝ)) 0 := ⟨0,by constructor <;> norm_num⟩
  have h := congrArg Prod.snd (neckAngularReflectionPoint_side 0 s right)
  cases right <;> exact h

theorem evenCircleC2_first_endpoint_zero {α : ℝ≥0} (F : EvenCircleC2Jet α) (right : Bool) :
    F.val.val.2.1 ((halfAngleEndpoint right).val : AddCircle (2*Real.pi)) = 0 := by
  let a := (halfAngleEndpoint right).val
  have hF := (mem_evenCircleC2Submodule_iff α F.val).mp F.property
  have hf : (fun x : ℝ => F.val.val.1 ((Real.pi-x : ℝ) : AddCircle (2*Real.pi))) =
      (fun x : ℝ => F.val.val.1 (x : AddCircle (2*Real.pi))) := by
    funext x
    rw [AddCircle.coe_sub]
    exact hF _
  have hd := (circleC2Jet_first_hasDerivAt F.val (Real.pi-a)).comp a
    ((hasDerivAt_const a Real.pi).sub (hasDerivAt_id a))
  change HasDerivAt (fun x : ℝ => F.val.val.1 ((Real.pi-x : ℝ) : AddCircle (2*Real.pi))) _ a at hd
  rw [hf] at hd
  have h := (circleC2Jet_first_hasDerivAt F.val a).unique hd
  have hs : ((Real.pi-a : ℝ) : AddCircle (2*Real.pi)) = (a : AddCircle (2*Real.pi)) := by
    rw [AddCircle.coe_sub]
    exact halfAngleEndpoint_circle_fixed right
  simp only [zero_sub,mul_neg_one,hs] at h
  linarith

def evenCircleC2RestrictionCLM (α : ℝ≥0) : EvenCircleC2Jet α →L[ℝ] HalfNeumannC2Jet α :=
  ((halfCircleC2RestrictionCLM α).domRestrict (evenCircleC2Submodule α)).codRestrict
    (halfNeumannC2Submodule α) (fun F => halfCircleC2Restriction_mem_neumann F.val (evenCircleC2_first_endpoint_zero F))


theorem evenCircleC2RestrictionCLM_injective (α : ℝ≥0) : Function.Injective (evenCircleC2RestrictionCLM α) := by
  intro F G h
  apply Subtype.ext
  apply circleC2Jet_ext_value
  have he : F.val.val.1 = G.val.val.1 := circle_eq_of_half_values_and_reflection _ _
    ((mem_evenCircleC2Submodule_iff α F.val).mp F.property)
    ((mem_evenCircleC2Submodule_iff α G.val).mp G.property) (fun x => by
      exact congrArg (fun K : HalfNeumannC2Jet α => K.val.val.1 x) h)
  intro θ
  exact congrArg (fun K : C(AddCircle (2*Real.pi),ℝ) => K θ) he

end Steklov.Realization.Analytic.Neck
