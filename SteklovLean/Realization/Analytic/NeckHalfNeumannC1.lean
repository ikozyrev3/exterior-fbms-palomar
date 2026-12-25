module

public import SteklovLean.Realization.Analytic.NeckHalfC1Restriction
public import SteklovLean.Realization.Analytic.NeckHalfNeumannC2

@[expose] public section

/-! Complete first-order half traces with genuine Neumann endpoint conditions. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def halfIntervalC1FirstEvalCLM (α : ℝ≥0) (right : Bool) : HalfIntervalC1Jet α →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (halfAngleEndpoint right)).comp ((sourceToContinuousCLM α).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      (intervalC1Submodule (show -(Real.pi/2) ≤ Real.pi/2 by linarith [Real.pi_pos]) α).subtypeL))

def halfNeumannC1Submodule (α : ℝ≥0) : Submodule ℝ (HalfIntervalC1Jet α) :=
  ⨅ right : Bool, (halfIntervalC1FirstEvalCLM α right).ker

theorem mem_halfNeumannC1Submodule_iff (α : ℝ≥0) (F : HalfIntervalC1Jet α) :
    F ∈ halfNeumannC1Submodule α ↔ ∀ right : Bool, values F.val.2 (halfAngleEndpoint right) = 0 := by
  simp only [halfNeumannC1Submodule,Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

theorem isClosed_halfNeumannC1Submodule (α : ℝ≥0) :
    IsClosed (halfNeumannC1Submodule α : Set (HalfIntervalC1Jet α)) := by
  simp only [halfNeumannC1Submodule,Submodule.coe_iInf]
  exact isClosed_iInter (fun right => (halfIntervalC1FirstEvalCLM α right).isClosed_ker)

abbrev HalfNeumannC1Jet (α : ℝ≥0) := halfNeumannC1Submodule α

instance halfNeumannC1NormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (HalfNeumannC1Jet α) :=
  Submodule.normedAddCommGroup _
instance halfNeumannC1NormedSpace (α : ℝ≥0) : NormedSpace ℝ (HalfNeumannC1Jet α) :=
  Submodule.normedSpace _
instance halfNeumannC1CompleteSpace (α : ℝ≥0) : CompleteSpace (HalfNeumannC1Jet α) :=
  (isClosed_halfNeumannC1Submodule α).completeSpace_coe


theorem halfCircleC1Restriction_mem_neumann {α : ℝ≥0} (F : CircleC1Jet α)
    (hF : ∀ right : Bool, values F.val.2 ((halfAngleEndpoint right).val : AddCircle (2*Real.pi)) = 0) :
    halfCircleC1RestrictionCLM α F ∈ halfNeumannC1Submodule α :=
  (mem_halfNeumannC1Submodule_iff α _).mpr hF

end Steklov.Realization.Analytic.Neck
