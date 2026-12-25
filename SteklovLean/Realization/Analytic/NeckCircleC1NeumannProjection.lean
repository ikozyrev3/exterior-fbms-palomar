module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import SteklovLean.Realization.Analytic.Holder.InvolutionAverage
public import SteklovLean.Realization.Analytic.NeckEvenCircleC1

@[expose] public section

/-! Genuine contractive Neumann symmetrization of complete circle C1 data. -/
noncomputable section
open Set
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def circleNeckReflection (θ : AddCircle (2*Real.pi)) : AddCircle (2*Real.pi) :=
  (Real.pi : AddCircle (2*Real.pi))-θ

theorem circleNeckReflection_isometry : Isometry circleNeckReflection := by
  apply Isometry.of_dist_eq
  intro θ φ
  change dist ((Real.pi : AddCircle (2*Real.pi))-θ) ((Real.pi : AddCircle (2*Real.pi))-φ)=dist θ φ
  rw [dist_eq_norm,show (Real.pi : AddCircle (2*Real.pi))-θ-((Real.pi : AddCircle (2*Real.pi))-φ)=φ-θ by abel,← dist_eq_norm,dist_comm]

def circleNeckReflectionSourceCLM (α : ℝ≥0) :
    Source (AddCircle (2*Real.pi)) α →L[ℝ] Source (AddCircle (2*Real.pi)) α :=
  nonexpandingSourcePullbackCLM α ⟨circleNeckReflection,circleNeckReflection_isometry.continuous⟩
    circleNeckReflection_isometry.lipschitzWith

def circleC1NeckReflectionCLM (α : ℝ≥0) : CircleC1Jet α →L[ℝ] CircleC1Jet α :=
  (((circleNeckReflectionSourceCLM α).prodMap (-circleNeckReflectionSourceCLM α)).comp
    (circleC1JetSubmodule α).subtypeL).codRestrict (circleC1JetSubmodule α) (fun f => by
      apply (mem_circleC1JetSubmodule_iff_derivative _).mpr
      intro t
      have h := (circleC1Jet_hasDerivAt f (Real.pi-t)).scomp t
        ((hasDerivAt_const t Real.pi).sub (hasDerivAt_id t))
      simpa only [Function.comp_def,Pi.sub_apply,id_eq,zero_sub,neg_smul,one_smul,AddCircle.coe_sub] using! h)

theorem circleC1NeckReflectionCLM_value (α : ℝ≥0) (f : CircleC1Jet α) (θ : AddCircle (2*Real.pi)) :
    values (circleC1NeckReflectionCLM α f).val.1 θ=values f.val.1 (circleNeckReflection θ) := rfl

theorem circleC1NeckReflectionCLM_involution (α : ℝ≥0) (f : CircleC1Jet α) :
    circleC1NeckReflectionCLM α (circleC1NeckReflectionCLM α f)=f := by
  apply circleC1Jet_ext_value
  intro θ
  rw [circleC1NeckReflectionCLM_value,circleC1NeckReflectionCLM_value]
  change values f.val.1 ((Real.pi : AddCircle (2*Real.pi))-((Real.pi : AddCircle (2*Real.pi))-θ))=_
  congr 1
  abel

theorem norm_circleC1NeckReflectionCLM_apply (α : ℝ≥0) (f : CircleC1Jet α) :
    ‖circleC1NeckReflectionCLM α f‖=‖f‖ := by
  have h (g : CircleC1Jet α) : ‖circleC1NeckReflectionCLM α g‖≤‖g‖ := by
    change max ‖circleNeckReflectionSourceCLM α g.val.1‖ ‖-(circleNeckReflectionSourceCLM α g.val.2)‖≤_
    rw [norm_neg]
    exact max_le
      ((norm_nonexpandingSourcePullback_le _ circleNeckReflection_isometry.lipschitzWith g.val.1).trans (le_max_left _ _))
      ((norm_nonexpandingSourcePullback_le _ circleNeckReflection_isometry.lipschitzWith g.val.2).trans (le_max_right _ _))
  apply le_antisymm (h f)
  simpa only [circleC1NeckReflectionCLM_involution] using h (circleC1NeckReflectionCLM α f)

def circleC1NeumannProjectionCLM (α : ℝ≥0) : CircleC1Jet α →L[ℝ] EvenCircleC1Jet α :=
  (involutionAverageCLM (circleC1NeckReflectionCLM α)).codRestrict (evenCircleC1Submodule α) (fun f => by
    apply (mem_evenCircleC1Submodule_iff α _).mpr
    intro θ
    exact congrArg (fun g : CircleC1Jet α => values g.val.1 θ)
      (involutionAverageCLM_invariant _ (circleC1NeckReflectionCLM_involution α) f))

def circleC1HalfNeumannRestrictionCLM (α : ℝ≥0) : CircleC1Jet α →L[ℝ] HalfNeumannC1Jet α :=
  (evenCircleC1RestrictionCLM α).comp (circleC1NeumannProjectionCLM α)

theorem norm_circleC1HalfNeumannRestrictionCLM_apply_le (α : ℝ≥0) (f : CircleC1Jet α) :
    ‖circleC1HalfNeumannRestrictionCLM α f‖≤‖f‖ :=
  (norm_evenCircleC1RestrictionCLM_apply_le α _).trans
    (norm_involutionAverageCLM_apply_le _ (norm_circleC1NeckReflectionCLM_apply α) f)

theorem circleC1HalfNeumannRestrictionCLM_value (α : ℝ≥0) (f : CircleC1Jet α) (x : NeckHalfAngle) :
    (circleC1HalfNeumannRestrictionCLM α f).val.val.1 x=
      (1/2 : ℝ)*(values f.val.1 (x.val : AddCircle (2*Real.pi))+
        values f.val.1 (circleNeckReflection (x.val : AddCircle (2*Real.pi)))) := rfl

end Steklov.Realization.Analytic.Neck
