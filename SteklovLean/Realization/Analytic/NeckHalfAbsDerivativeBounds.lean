module

public import SteklovLean.Realization.Analytic.NeckHalfAbsDerivativeEquiv
public import SteklovLean.RegularEndGraph

@[expose] public section

/-! Exact half Fourier reading and explicit norm bound for the inverse. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder

theorem halfNeumannC1Jet_ext_value {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (f g : HalfNeumannC1Jet α)
    (hv : ∀ x, f.val.val.1 x=g.val.val.1 x) : f=g := by
  apply (halfNeumannC1EquivEvenCircle hα0 hα1).injective
  apply Subtype.ext
  apply circleC1Jet_ext_value
  let F := halfNeumannC1EvenExtension hα0 hα1 f
  let G := halfNeumannC1EvenExtension hα0 hα1 g
  have he : sourceToContinuousCLM α F.val.val.1=sourceToContinuousCLM α G.val.val.1 :=
    circle_eq_of_half_values_and_reflection _ _
      ((mem_evenCircleC1Submodule_iff α F.val).mp F.property)
      ((mem_evenCircleC1Submodule_iff α G.val).mp G.property) (fun x =>
        (halfNeumannC1ValueMap_on_interval hα0 f x).trans
          ((hv x).trans (halfNeumannC1ValueMap_on_interval hα0 g x).symm))
  intro θ
  exact congrArg (fun K : C(AddCircle (2*Real.pi),ℝ) => K θ) he

theorem halfMeanZeroAbsDerivativeCLM_fourier_value {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : HalfMeanZeroC2Jet α) (x : NeckHalfAngle) :
    (halfMeanZeroAbsDerivativeCLM hα0 hα1 f).val.val.val.1 x=
      halfNeumannPrincipalValue f.val x := by
  change values (nonconstantAbsDerivativeCLM hα0 hα1
    (halfNeumannC2EvenExtensionCLM α f.val).val).val.1 (x.val : AddCircle (2*Real.pi))=_
  exact (nonconstantAbsDerivativeCLM_value hα0 hα1 _ _).trans
    (halfNeumannPrincipalValue_eq_full f.val x).symm

theorem halfMeanZeroPrincipalEndCLM_eq_absDerivative {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (right : Bool)
    (p : HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) :
    halfMeanZeroPrincipalEndCLM hα0 hα1 right p=
      halfMeanZeroAbsDerivativeCLM hα0 hα1 (if right then p.2 else p.1) := by
  apply Subtype.ext
  apply halfNeumannC1Jet_ext_value hα0 hα1.le
  intro x
  exact (halfMeanZeroPrincipalEndCLM_fourier_value hα0 hα1 right p x).trans (by
    cases right <;> exact (halfMeanZeroAbsDerivativeCLM_fourier_value hα0 hα1 _ x).symm)


end Steklov.Realization.Analytic.Neck
