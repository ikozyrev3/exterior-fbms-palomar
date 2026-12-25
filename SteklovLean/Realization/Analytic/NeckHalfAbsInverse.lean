module

public import SteklovLean.Realization.Analytic.NeckAbsDerivativeEven
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroExtension

@[expose] public section

/-! Actual half Neumann inverse candidate, transported through genuine even
extension and restriction. Both mean-zero conditions use actual integrals. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_95c64745_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def halfAbsInverseEvenCLM {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    HalfMeanZeroC1Jet α →L[ℝ] EvenCircleC2Jet α :=
  (((circleMeanZeroC2Submodule α).subtypeL.comp
    (meanZeroAbsDerivativeEquiv hα0 hα1).symm.toContinuousLinearMap).comp
      (halfMeanZeroC1ExtensionCLM hα0 hα1.le)).codRestrict (evenCircleC2Submodule α)
        (fun g => meanZeroAbsDerivativeEquiv_symm_mem_even hα0 hα1 _
          (halfMeanZeroC1ExtensionCLM_mem_even hα0 hα1.le g))

theorem halfAbsInverseEvenCLM_restriction_mean_zero {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (g : HalfMeanZeroC1Jet α) :
    halfNeumannC2MeanCLM α
      (evenCircleC2RestrictionCLM α (halfAbsInverseEvenCLM hα0 hα1 g))=0 := by
  exact (halfNeumannC2MeanCLM_evenRestriction α _).trans
    ((mem_circleMeanZeroC2Submodule_iff _).mp
      ((meanZeroAbsDerivativeEquiv hα0 hα1).symm
        (halfMeanZeroC1ExtensionCLM hα0 hα1.le g)).property)

def halfAbsInverseCLM {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    HalfMeanZeroC1Jet α →L[ℝ] HalfMeanZeroC2Jet α :=
  ((evenCircleC2RestrictionCLM α).comp (halfAbsInverseEvenCLM hα0 hα1)).codRestrict
    (halfMeanZeroC2Submodule α) (halfAbsInverseEvenCLM_restriction_mean_zero hα0 hα1)

theorem halfAbsInverseCLM_extension {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (g : HalfMeanZeroC1Jet α) :
    halfMeanZeroC2ExtensionCLM α (halfAbsInverseCLM hα0 hα1 g)=
      (meanZeroAbsDerivativeEquiv hα0 hα1).symm
        (halfMeanZeroC1ExtensionCLM hα0 hα1.le g) := by
  apply Subtype.ext
  change (halfNeumannC2EvenExtension
    (evenCircleC2RestrictionCLM α (halfAbsInverseEvenCLM hα0 hα1 g))).val=
      (halfAbsInverseEvenCLM hα0 hα1 g).val
  exact congrArg (fun F : EvenCircleC2Jet α => F.val)
    (halfNeumannC2EvenExtension_restriction (halfAbsInverseEvenCLM hα0 hα1 g))

theorem halfAbsInverseCLM_full_equation {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (g : HalfMeanZeroC1Jet α) :
    meanZeroAbsDerivativeCLM hα0 hα1
      (halfMeanZeroC2ExtensionCLM α (halfAbsInverseCLM hα0 hα1 g))=
        halfMeanZeroC1ExtensionCLM hα0 hα1.le g := by
  exact (congrArg (meanZeroAbsDerivativeCLM hα0 hα1)
    (halfAbsInverseCLM_extension hα0 hα1 g)).trans
      ((meanZeroAbsDerivativeEquiv hα0 hα1).apply_symm_apply _)

end Steklov.Realization.Analytic.Neck
