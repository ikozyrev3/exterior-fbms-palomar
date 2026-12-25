module

public import SteklovLean.Realization.Analytic.NeckHalfAbsInverse

@[expose] public section

/-! Genuine mean-zero half Neumann trace isomorphism, with the original
half Fourier multiplier as its forward map. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

def halfMeanZeroEvenPrincipalCLM {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    HalfMeanZeroC2Jet α →L[ℝ] EvenCircleC1Jet α :=
  ((nonconstantAbsDerivativeCLM hα0 hα1).comp
    ((circleMeanZeroC2Submodule α).subtypeL.comp (halfMeanZeroC2ExtensionCLM α))).codRestrict
      (evenCircleC1Submodule α) (fun f => nonconstantAbsDerivativeCLM_mem_even hα0 hα1
        (halfNeumannC2EvenExtension f.val))

def halfMeanZeroAbsDerivativeCLM {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    HalfMeanZeroC2Jet α →L[ℝ] HalfMeanZeroC1Jet α :=
  ((evenCircleC1RestrictionCLM α).comp (halfMeanZeroEvenPrincipalCLM hα0 hα1)).codRestrict
    (halfMeanZeroC1Submodule α) (fun f =>
      (halfNeumannC1MeanCLM_evenRestriction α _).trans
        (nonconstantAbsDerivativeCLM_mem_meanZero hα0 hα1
          (halfMeanZeroC2ExtensionCLM α f).val))

theorem halfMeanZeroAbsDerivativeCLM_extension {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : HalfMeanZeroC2Jet α) :
    halfMeanZeroC1ExtensionCLM hα0 hα1.le (halfMeanZeroAbsDerivativeCLM hα0 hα1 f)=
      meanZeroAbsDerivativeCLM hα0 hα1 (halfMeanZeroC2ExtensionCLM α f) := by
  apply Subtype.ext
  change (halfNeumannC1EvenExtension hα0 hα1.le
    (evenCircleC1RestrictionCLM α (halfMeanZeroEvenPrincipalCLM hα0 hα1 f))).val=
      (halfMeanZeroEvenPrincipalCLM hα0 hα1 f).val
  exact congrArg (fun F : EvenCircleC1Jet α => F.val)
    (halfNeumannC1EvenExtension_restriction hα0 hα1.le _)

theorem halfMeanZeroC1ExtensionCLM_injective {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) :
    Function.Injective (halfMeanZeroC1ExtensionCLM hα0 hα1) := by
  intro f g h
  apply Subtype.ext
  have he : halfNeumannC1EvenExtension hα0 hα1 f.val=
      halfNeumannC1EvenExtension hα0 hα1 g.val := by
    apply Subtype.ext
    exact congrArg (fun F : CircleMeanZeroC1Jet α => F.val) h
  exact (halfNeumannC1EquivEvenCircle hα0 hα1).injective he

theorem halfMeanZeroC2ExtensionCLM_injective (α : ℝ≥0) :
    Function.Injective (halfMeanZeroC2ExtensionCLM α) := by
  intro f g h
  apply Subtype.ext
  have he : halfNeumannC2EvenExtension f.val=halfNeumannC2EvenExtension g.val := by
    apply Subtype.ext
    exact congrArg (fun F : CircleMeanZeroC2Jet α => F.val) h
  exact (halfNeumannC2EquivEvenCircle α).injective he

theorem halfMeanZeroAbsDerivativeCLM_inverse_right {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (g : HalfMeanZeroC1Jet α) :
    halfMeanZeroAbsDerivativeCLM hα0 hα1 (halfAbsInverseCLM hα0 hα1 g)=g := by
  apply halfMeanZeroC1ExtensionCLM_injective hα0 hα1.le
  exact (halfMeanZeroAbsDerivativeCLM_extension hα0 hα1 _).trans
    (halfAbsInverseCLM_full_equation hα0 hα1 g)

theorem halfMeanZeroAbsDerivativeCLM_inverse_left {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : HalfMeanZeroC2Jet α) :
    halfAbsInverseCLM hα0 hα1 (halfMeanZeroAbsDerivativeCLM hα0 hα1 f)=f := by
  apply halfMeanZeroC2ExtensionCLM_injective α
  exact (halfAbsInverseCLM_extension hα0 hα1 _).trans
    ((congrArg (meanZeroAbsDerivativeEquiv hα0 hα1).symm
      (halfMeanZeroAbsDerivativeCLM_extension hα0 hα1 f)).trans
        ((meanZeroAbsDerivativeEquiv hα0 hα1).symm_apply_apply _))

def halfMeanZeroAbsDerivativeEquiv {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    HalfMeanZeroC2Jet α ≃L[ℝ] HalfMeanZeroC1Jet α where
  toLinearEquiv :=
    { toLinearMap := (halfMeanZeroAbsDerivativeCLM hα0 hα1).toLinearMap
      invFun := halfAbsInverseCLM hα0 hα1
      left_inv := halfMeanZeroAbsDerivativeCLM_inverse_left hα0 hα1
      right_inv := halfMeanZeroAbsDerivativeCLM_inverse_right hα0 hα1 }
  continuous_toFun := (halfMeanZeroAbsDerivativeCLM hα0 hα1).continuous
  continuous_invFun := (halfAbsInverseCLM hα0 hα1).continuous

end Steklov.Realization.Analytic.Neck
