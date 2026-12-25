module

public import SteklovLean.Realization.Analytic.NeckHalfC1Equivalence
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroC1
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroC2

@[expose] public section

/-! Bounded actual even extension of the mean-zero half traces, with exact
Haar/interval mean adapters in both regularities. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_7a742735_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem halfNeumannC2MeanCLM_evenRestriction (α : ℝ≥0) (f : EvenCircleC2Jet α) :
    halfNeumannC2MeanCLM α (evenCircleC2RestrictionCLM α f)=
      circleMean (2*Real.pi) f.val.val.1 := by
  have h := circleMean_halfNeumannC2_extension α (evenCircleC2RestrictionCLM α f)
  exact h.symm.trans (congrArg (fun F : EvenCircleC2Jet α =>
    circleMean (2*Real.pi) F.val.val.1) (halfNeumannC2EvenExtension_restriction f))

theorem halfMeanZeroC1_extension_mean_zero {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (f : HalfMeanZeroC1Jet α) :
    circleC1MeanCLM α (halfNeumannC1EvenExtensionCLM hα0 hα1 f.val).val=0 := by
  have h := halfNeumannC1MeanCLM_evenRestriction α
    (halfNeumannC1EvenExtension hα0 hα1 f.val)
  exact h.symm.trans ((congrArg (halfNeumannC1MeanCLM α)
    (evenCircleC1Restriction_extension hα0 hα1 f.val)).trans f.property)

def halfMeanZeroC1ExtensionCLM {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) :
    HalfMeanZeroC1Jet α →L[ℝ] CircleMeanZeroC1Jet α :=
  (((evenCircleC1Submodule α).subtypeL.comp (halfNeumannC1EvenExtensionCLM hα0 hα1)).comp
    (halfMeanZeroC1Submodule α).subtypeL).codRestrict (circleMeanZeroC1Submodule α)
      (fun f => halfMeanZeroC1_extension_mean_zero hα0 hα1 f)

theorem halfMeanZeroC1ExtensionCLM_mem_even {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (f : HalfMeanZeroC1Jet α) :
    (halfMeanZeroC1ExtensionCLM hα0 hα1 f).val∈evenCircleC1Submodule α :=
  (halfNeumannC1EvenExtension hα0 hα1 f.val).property

def halfMeanZeroC2ExtensionCLM (α : ℝ≥0) :
    HalfMeanZeroC2Jet α →L[ℝ] CircleMeanZeroC2Jet α :=
  (((evenCircleC2Submodule α).subtypeL.comp (halfNeumannC2EvenExtensionCLM α)).comp
    (halfMeanZeroC2Submodule α).subtypeL).codRestrict (circleMeanZeroC2Submodule α)
      (fun f => (mem_circleMeanZeroC2Submodule_iff _).mpr (halfMeanZeroC2_extension_mean_zero α f))

theorem halfMeanZeroC2ExtensionCLM_mem_even (α : ℝ≥0) (f : HalfMeanZeroC2Jet α) :
    (halfMeanZeroC2ExtensionCLM α f).val∈evenCircleC2Submodule α :=
  (halfNeumannC2EvenExtension f.val).property

end Steklov.Realization.Analytic.Neck
