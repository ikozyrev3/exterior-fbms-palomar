module

public import SteklovLean.Realization.Analytic.NeckCircleDerivativeFromMoments
public import SteklovLean.Realization.Analytic.NeckFlatInteriorMixedContribution
public import SteklovLean.Realization.Analytic.NeckHigherTangentialDerivativeMoments

@[expose] public section

/-! Genuine radial differentiation of the original angular derivative and equality of both mixed orders. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_89c95069_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalFlatInteriorMixedContinuation {S δ : ℝ} (hS : 1 ≤ S) (hδ : 0 < δ) (hδS : δ ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α) (s : ℝ) :
    C(AddCircle (2*Real.pi),ℝ) :=
  (⟨fun p => globalFlatInteriorMixedContribution S q p.1.val p.2,
    continuous_globalFlatInteriorMixedContribution_strip hS hδ hα0 q⟩ :
      C(Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi),ℝ)).curry
    (projIcc (-S+δ) (S-δ) (by linarith) s)

theorem continuous_globalFlatInteriorMixedContinuation {S δ : ℝ}
    (hS : 1 ≤ S) (hδ : 0 < δ) (hδS : δ ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) :
    Continuous (globalFlatInteriorMixedContinuation hS hδ hδS hα0 q) := by
  let F : C(Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi),ℝ) :=
    ⟨_,continuous_globalFlatInteriorMixedContribution_strip hS hδ hα0 q⟩
  exact F.curry.continuous.comp continuous_projIcc

theorem globalFlatInteriorMixedContinuation_on_strip {S δ s : ℝ}
    (hS : 1 ≤ S) (hδ : 0 < δ) (hδS : δ ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (hs : s ∈ Icc (-S+δ) (S-δ)) :
    globalFlatInteriorMixedContinuation hS hδ hδS hα0 q s = globalFlatInteriorMixedContribution S q s := by
  ext θ
  change globalFlatInteriorMixedContribution S q (projIcc (-S+δ) (S-δ) (by linarith) s).val θ = _
  rw [projIcc_of_mem _ hs]

def continuedHigherTangentialDerivativeCircle {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : ℝ) : C(AddCircle (2*Real.pi),ℝ) :=
  higherTangentialDerivativeCircle hS hα0 q (projIcc (-S) S (by linarith) s)

theorem continuedHigherTangentialDerivativeCircle_on_neck {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : Icc (-S) S) :
    continuedHigherTangentialDerivativeCircle hS hα0 q s.val = higherTangentialDerivativeCircle hS hα0 q s := by
  unfold continuedHigherTangentialDerivativeCircle
  rw [projIcc_of_mem _ s.property]

theorem higherTangentialMoment_hasDerivAt_interior {S δ t : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) (hδS : δ ≤ S) (ht : t ∈ Ioo (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (sine : Bool) (n : ℕ) :
    HasDerivAt (fun x => continuousAngularMomentCLM sine (n : ℤ)
      (continuedHigherTangentialDerivativeCircle hS hα0 q x))
      (continuousAngularMomentCLM sine (n : ℤ)
        (globalFlatInteriorMixedContinuation hS hδ hδS hα0
          (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) t)) t := by
  have htc : t ∈ Icc (-S+δ) (S-δ) := ⟨ht.1.le,ht.2.le⟩
  rw [globalFlatInteriorMixedContinuation_on_strip hS hδ hδS hα0 _ htc]
  by_cases hn : n < 2
  · have he : (fun x => continuousAngularMomentCLM sine (n : ℤ)
        (continuedHigherTangentialDerivativeCircle hS hα0 q x)) = fun _ => 0 := by
      funext x
      exact higherTangentialDerivativeCircle_low_moment hS hα0 q _ sine ⟨n,hn⟩
    rw [he,higherFlatInteriorMixedContribution_low_moment hS hδ htc hα0 hα1 q sine ⟨n,hn⟩]
    exact hasDerivAt_const t 0
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    rw [higherFlatInteriorMixedContribution_moment hS hδ htc hα0 hα1 q sine k]
    have hu := angularParticularMode_c2 (show 0 ≤ S by linarith) q (!sine) (k+2) (by omega)
    apply (((hu.differentiable (by norm_num) t).hasDerivAt.div_const 2).const_mul
      (if sine then -((k+2 : ℕ) : ℝ) else ((k+2 : ℕ) : ℝ))).congr_of_eventuallyEq
    have htneck : t ∈ Ioo (-S) S := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    filter_upwards [Ioo_mem_nhds htneck.1 htneck.2] with x hx
    rw [continuedHigherTangentialDerivativeCircle_on_neck hS hα0 q ⟨x,hx.1.le,hx.2.le⟩,
      higherTangentialDerivativeCircle_moment hS hα0 q _ sine k]
    ring

theorem hasDerivAt_higherTangentialCircle_radial {S δ t : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) (hδS : δ ≤ S) (ht : t ∈ Ioo (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) :
    HasDerivAt (continuedHigherTangentialDerivativeCircle hS hα0 q)
      (globalFlatInteriorMixedContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) t) t := by
  have h := hasDerivAt_circleMap_of_momentDerivatives ht
    (continuedHigherTangentialDerivativeCircle hS hα0 q)
    (globalFlatInteriorMixedContinuation hS hδ hδS hα0
      (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)))
    (continuous_globalFlatInteriorMixedContinuation hS hδ hδS hα0 _)
    (fun x hx sine n => higherTangentialMoment_hasDerivAt_interior hS hδ hδS hx hα0 hα1 q sine n)
  rw [globalFlatInteriorMixedContinuation_on_strip hS hδ hδS hα0 _ ⟨ht.1.le,ht.2.le⟩] at h
  exact h


end Steklov.Realization.Analytic.Neck
