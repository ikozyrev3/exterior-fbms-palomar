module

public import SteklovLean.Realization.Analytic.NeckCompatibleCanonicalUniqueness
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroC2
public import SteklovLean.Realization.Analytic.NeckHalfNonconstantResponse

@[expose] public section

/-! Exact half Dirichlet endpoints from actual half means and true Neumann
symmetrization, rather than additional endpoint assumptions on the solution. -/
noncomputable section
open Set
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_8711abd0_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem halfNonconstantCompatibleCLM_endpoint_of_zero_mean (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold≤S) {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f g : HalfNeumannC2Jet α) (hf : halfNeumannC2MeanCLM α f=0) (hg : halfNeumannC2MeanCLM α g=0)
    (right : Bool) (x : NeckHalfAngle) :
    values (halfNonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.val.1
      (cylinderEndpoint (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) right,
        (x.val : AddCircle (2*Real.pi))) = if right then g.val.val.1 x else f.val.val.1 x := by
  let F := halfNeumannC2EquivEvenCircle α f
  let G := halfNeumannC2EquivEvenCircle α g
  let U := nonconstantCompatibleCLM χ hS hα0 hα1 (F.val,G.val)
  let t := cylinderEndpoint (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) right
  let θ : AddCircle (2*Real.pi) := (x.val : AddCircle (2*Real.pi))
  have hF : circleMean (2*Real.pi) F.val.val.1=0 := (circleMean_halfNeumannC2_extension α f).trans hf
  have hG : circleMean (2*Real.pi) G.val.val.1=0 := (circleMean_halfNeumannC2_extension α g).trans hg
  have he (φ : AddCircle (2*Real.pi)) : values U.val.1 (t,φ)=
      if right then G.val.val.1 φ else F.val.val.1 φ :=
    nonconstantCompatibleCLM_endpoint_of_zero_mean χ hS hα0 hα1 F.val G.val hF hG right φ
  change (1/2 : ℝ)*(values U.val.1 (t,θ)+values U.val.1 (t,(Real.pi : AddCircle (2*Real.pi))-θ))=_
  calc
    _ = (1/2 : ℝ)*((if right then G.val.val.1 θ else F.val.val.1 θ)+
        (if right then G.val.val.1 ((Real.pi : AddCircle (2*Real.pi))-θ)
          else F.val.val.1 ((Real.pi : AddCircle (2*Real.pi))-θ))) :=
      congrArg₂ (fun a b : ℝ => (1/2 : ℝ)*(a+b)) (he θ) (he ((Real.pi : AddCircle (2*Real.pi))-θ))
    _ = _ := by
      have hFr := (mem_evenCircleC2Submodule_iff α F.val).mp F.property θ
      have hGr := (mem_evenCircleC2Submodule_iff α G.val).mp G.property θ
      have hFx : F.val.val.1 θ=f.val.val.1 x := halfNeumannC2EquivEvenCircle_restrict_value f x
      have hGx : G.val.val.1 θ=g.val.val.1 x := halfNeumannC2EquivEvenCircle_restrict_value g x
      cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith only [hFr,hGr,hFx,hGx]

def halfMeanZeroCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold≤S)
    {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ]
      neckAngularInvariantJetSubmodule (zero_le_one.trans (firstDNThreshold_one_le.trans hS)) α :=
  (halfNonconstantCompatibleCLM χ hS hα0 hα1).comp (halfMeanZeroBoundaryInclusionCLM α)


end Steklov.Realization.Analytic.Neck
