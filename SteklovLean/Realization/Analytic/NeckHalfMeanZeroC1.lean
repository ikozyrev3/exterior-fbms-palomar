module

public import SteklovLean.Realization.Analytic.NeckHalfNonconstantGauges

@[expose] public section

/-! Actual normalized half mean and complete mean-zero Neumann C1 carrier.
Restriction after genuine reflection averaging preserves the full Haar mean. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_b2047643_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def halfNeumannC1MeanCLM (α : ℝ≥0) : HalfNeumannC1Jet α →L[ℝ] ℝ :=
  Real.pi⁻¹ • (intervalIntegralCLM (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos])
    (-(Real.pi/2)) (Real.pi/2)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        ((intervalC1Submodule (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos]) α).subtypeL.comp
          (halfNeumannC1Submodule α).subtypeL))

set_option maxHeartbeats 800000 in
theorem halfNeumannC1MeanCLM_evenRestriction (α : ℝ≥0) (F : EvenCircleC1Jet α) :
    halfNeumannC1MeanCLM α (evenCircleC1RestrictionCLM α F)=circleC1MeanCLM α F.val := by
  have h := haar_eq_half_interval_of_reflection (sourceToContinuousCLM α F.val.val.1)
    ((mem_evenCircleC1Submodule_iff α F.val).mp F.property)
  rw [circleC1MeanCLM_apply]
  change Real.pi⁻¹*intervalIntegralCLM _ (-(Real.pi/2)) (Real.pi/2)
    (evenCircleC1RestrictionCLM α F).val.val.1 = ∫ θ, values F.val.val.1 θ ∂AddCircle.haarAddCircle
  have hi : (∫ θ, values F.val.val.1 θ ∂AddCircle.haarAddCircle)=Real.pi⁻¹*
      ∫ x in (-(Real.pi/2))..(Real.pi/2), values F.val.val.1 (x : AddCircle (2*Real.pi)) := by
    simpa only using! h
  rw [hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  have hm : θ∈Icc (-(Real.pi/2)) (Real.pi/2) := by
    simpa only [uIcc_of_le (show -(Real.pi/2)≤Real.pi/2 by linarith [Real.pi_pos])] using hθ
  rw [show intervalExtension _ (evenCircleC1RestrictionCLM α F).val.val.1 θ=
      (evenCircleC1RestrictionCLM α F).val.val.1 ⟨θ,hm⟩ from intervalExtension_on_interval _ _ ⟨θ,hm⟩]
  rfl

theorem circleC1NeckReflectionCLM_mean (α : ℝ≥0) (F : CircleC1Jet α) :
    circleC1MeanCLM α (circleC1NeckReflectionCLM α F)=circleC1MeanCLM α F :=
  zero_moment_halfReflection (sourceToContinuousCLM α F.val.1)

theorem circleC1NeumannProjectionCLM_mean (α : ℝ≥0) (F : CircleC1Jet α) :
    circleC1MeanCLM α (circleC1NeumannProjectionCLM α F).val=circleC1MeanCLM α F := by
  change circleC1MeanCLM α ((1/2 : ℝ) • (F+circleC1NeckReflectionCLM α F))=_
  rw [map_smul,map_add,circleC1NeckReflectionCLM_mean]
  change (1/2 : ℝ)*(circleC1MeanCLM α F+circleC1MeanCLM α F)=_
  ring

theorem halfNeumannC1MeanCLM_neumannRestriction (α : ℝ≥0) (F : CircleC1Jet α) :
    halfNeumannC1MeanCLM α (circleC1HalfNeumannRestrictionCLM α F)=circleC1MeanCLM α F :=
  (halfNeumannC1MeanCLM_evenRestriction α (circleC1NeumannProjectionCLM α F)).trans
    (circleC1NeumannProjectionCLM_mean α F)

def halfMeanZeroC1Submodule (α : ℝ≥0) : Submodule ℝ (HalfNeumannC1Jet α) :=
  (halfNeumannC1MeanCLM α).ker


abbrev HalfMeanZeroC1Jet (α : ℝ≥0) := halfMeanZeroC1Submodule α
instance halfMeanZeroC1NormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (HalfMeanZeroC1Jet α) :=
  Submodule.normedAddCommGroup _
instance halfMeanZeroC1NormedSpace (α : ℝ≥0) : NormedSpace ℝ (HalfMeanZeroC1Jet α) :=
  Submodule.normedSpace _

end Steklov.Realization.Analytic.Neck
