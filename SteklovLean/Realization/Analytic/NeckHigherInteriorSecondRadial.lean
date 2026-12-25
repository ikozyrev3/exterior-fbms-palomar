module

public import SteklovLean.Realization.Analytic.NeckCircleDerivativeFromMoments
public import SteklovLean.Realization.Analytic.NeckHigherFlatLowMoments
public import SteklovLean.Realization.Analytic.NeckInteriorRadialContinuations

@[expose] public section

/-! The reconstructed continuous interior field is the actual derivative of the original first radial derivative. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_bb904b96_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem second_deriv_div_const_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c t : ℝ) :
    deriv (deriv (fun x => f x/c)) t = deriv (deriv f) t/c := by
  have he : deriv (fun x => f x/c) = fun x => deriv f x/c :=
    funext fun x => ((hf.differentiable (by norm_num) x).hasDerivAt.div_const c).deriv
  rw [he,((hf.differentiable_deriv_two t).hasDerivAt.div_const c).deriv]

theorem higherRadialMoment_hasDerivAt_interior {S δ t : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) (hδS : δ ≤ S) (ht : t ∈ Ioo (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (sine : Bool) (n : ℕ) :
    HasDerivAt (fun x => continuousAngularMomentCLM sine (n : ℤ)
      (continuedHigherRadialDerivativeCircle hS hα0 q x))
      (continuousAngularMomentCLM sine (n : ℤ)
        (globalFlatInteriorRadialContinuation (show 0 < S by linarith) hδ hδS hα0
          (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
            (higherAngularFlatSource hS hα0 hα1 q)) t)) t := by
  have htc : t ∈ Icc (-S+δ) (S-δ) := ⟨ht.1.le,ht.2.le⟩
  rw [globalFlatInteriorRadialContinuation_on_strip _ hδ hδS hα0 _ htc]
  by_cases hn : n < 2
  · have he : (fun x => continuousAngularMomentCLM sine (n : ℤ)
        (continuedHigherRadialDerivativeCircle hS hα0 q x)) = fun _ => 0 := by
      funext x
      exact higherRadialDerivativeCircle_low_moment hS hα0 q _ sine ⟨n,hn⟩
    rw [he,higherFlatInteriorRadialContribution_low_moment hS hδ htc hα0 hα1 q sine ⟨n,hn⟩]
    exact hasDerivAt_const t 0
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    have hu := angularParticularMode_c2 (show 0 ≤ S by linarith) q sine (k+2) (by omega)
    have hv := higherAngularHalfMode_second_eq_interiorContribution hS hδ htc hα0 hα1 q sine k
    rw [second_deriv_div_const_of_contDiff hu 2 t] at hv
    rw [← hv]
    apply ((hu.differentiable_deriv_two t).hasDerivAt.div_const 2).congr_of_eventuallyEq
    have htneck : t ∈ Ioo (-S) S := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    filter_upwards [Ioo_mem_nhds htneck.1 htneck.2] with x hx
    rw [continuedHigherRadialDerivativeCircle_on_neck hS hα0 q ⟨x,hx.1.le,hx.2.le⟩,
      higherRadialDerivativeCircle_moment hS hα0 q _ sine k]

theorem hasDerivAt_higherRadialDerivativeCircle_interior {S δ t : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) (hδS : δ ≤ S) (ht : t ∈ Ioo (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α) :
    HasDerivAt (continuedHigherRadialDerivativeCircle hS hα0 q)
      (globalFlatInteriorRadialContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
          (higherAngularFlatSource hS hα0 hα1 q)) t) t := by
  have h := hasDerivAt_circleMap_of_momentDerivatives ht
    (continuedHigherRadialDerivativeCircle hS hα0 q)
    (globalFlatInteriorRadialContinuation (show 0 < S by linarith) hδ hδS hα0
      (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)))
    (continuous_globalFlatInteriorRadialContinuation _ hδ hδS hα0 _)
    (fun x hx sine n => higherRadialMoment_hasDerivAt_interior hS hδ hδS hx hα0 hα1 q sine n)
  rw [globalFlatInteriorRadialContinuation_on_strip _ hδ hδS hα0 _ ⟨ht.1.le,ht.2.le⟩] at h
  exact h

theorem hasDerivAt_higherRadialDerivativeValue_interior {S δ t : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) (hδS : δ ≤ S) (ht : t ∈ Ioo (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivAt (fun x => continuedHigherRadialDerivativeCircle hS hα0 q x θ)
      (globalFlatInteriorRadialContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
          (higherAngularFlatSource hS hα0 hα1 q)) t θ) t := by
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ θ
  have h := L.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_higherRadialDerivativeCircle_interior hS hδ hδS ht hα0 hα1 q)
  simpa only [L,Function.comp_def] using! h


end Steklov.Realization.Analytic.Neck
