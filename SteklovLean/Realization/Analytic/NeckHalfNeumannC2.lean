module

public import SteklovLean.Realization.Analytic.NeckHalfC2Restriction

@[expose] public section

/-! A complete actual C2,alpha half trace carrier with Neumann endpoint conditions. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set

abbrev HalfIntervalC2Jet (α : ℝ≥0) :=
  IntervalJet (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) α

def halfAngleEndpoint (right : Bool) : NeckHalfAngle :=
  if right then ⟨Real.pi/2,by constructor <;> linarith [Real.pi_pos]⟩
  else ⟨-(Real.pi/2),by constructor <;> linarith [Real.pi_pos]⟩

def halfIntervalFirstEvalCLM (α : ℝ≥0) (right : Bool) : HalfIntervalC2Jet α →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ (halfAngleEndpoint right)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (jetSubmodule (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) α).subtypeL))

def halfNeumannC2Submodule (α : ℝ≥0) : Submodule ℝ (HalfIntervalC2Jet α) :=
  ⨅ right : Bool, (halfIntervalFirstEvalCLM α right).ker

theorem mem_halfNeumannC2Submodule_iff (α : ℝ≥0) (F : HalfIntervalC2Jet α) :
    F ∈ halfNeumannC2Submodule α ↔ ∀ right : Bool, F.val.2.1 (halfAngleEndpoint right) = 0 := by
  simp only [halfNeumannC2Submodule,Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

theorem isClosed_halfNeumannC2Submodule (α : ℝ≥0) :
    IsClosed (halfNeumannC2Submodule α : Set (HalfIntervalC2Jet α)) := by
  simp only [halfNeumannC2Submodule,Submodule.coe_iInf]
  exact isClosed_iInter (fun right => (halfIntervalFirstEvalCLM α right).isClosed_ker)

abbrev HalfNeumannC2Jet (α : ℝ≥0) := halfNeumannC2Submodule α

instance halfNeumannC2NormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (HalfNeumannC2Jet α) :=
  Submodule.normedAddCommGroup _
instance halfNeumannC2NormedSpace (α : ℝ≥0) : NormedSpace ℝ (HalfNeumannC2Jet α) :=
  Submodule.normedSpace _
instance halfNeumannC2CompleteSpace (α : ℝ≥0) : CompleteSpace (HalfNeumannC2Jet α) :=
  (isClosed_halfNeumannC2Submodule α).completeSpace_coe


theorem halfCircleC2Restriction_mem_neumann {α : ℝ≥0} (F : CircleC2Jet α)
    (hF : ∀ right : Bool, F.val.2.1 ((halfAngleEndpoint right).val : AddCircle (2*Real.pi)) = 0) :
    halfCircleC2RestrictionCLM α F ∈ halfNeumannC2Submodule α :=
  (mem_halfNeumannC2Submodule_iff α _).mpr hF

end Steklov.Realization.Analytic.Neck
