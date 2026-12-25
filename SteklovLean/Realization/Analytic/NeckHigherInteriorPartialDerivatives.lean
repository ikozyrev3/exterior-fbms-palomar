module

public import SteklovLean.Realization.Analytic.NeckHigherInteriorAngularRadial
public import SteklovLean.Realization.Analytic.NeckHigherInteriorRealFields
public import SteklovLean.Realization.Analytic.NeckHigherInteriorSecondAngular
public import SteklovLean.Realization.Analytic.NeckInteriorStripContinuity

@[expose] public section

/-! Actual coordinate derivative identities for the explicit real fields of the original higher height. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set

theorem hasDerivAt_higherInteriorHeightLift_radial {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (p : ℝ × ℝ) (hp : p ∈ Ioo (-S) S ×ˢ univ) :
    HasDerivAt (fun x => higherInteriorHeightLift hS q (x,p.2)) (higherInteriorRadialLift hS hα0 q p) p.1 := by
  have he : (fun x => higherInteriorHeightLift hS q (x,p.2)) =ᶠ[𝓝 p.1]
      (fun x => ∑' n, higherAngularRadialTerm (show 0 ≤ S by linarith) q n (p.2 : AddCircle (2*Real.pi)) x) := by
    filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with x hx
    unfold higherInteriorHeightLift continuedHigherAngularHeight extendNeckSource
    dsimp only [Function.comp_apply]
    rw [projIcc_of_mem _ ⟨hx.1.le,hx.2.le⟩]
    rfl
  have hv : higherInteriorRadialLift hS hα0 q p =
      higherAngularRadialDerivativeSum (show 0 ≤ S by linarith) q (⟨p.1,hp.1.1.le,hp.1.2.le⟩,(p.2 : AddCircle (2*Real.pi))) := by
    unfold higherInteriorRadialLift
    rw [continuedHigherRadialDerivativeCircle_on_neck hS hα0 q ⟨p.1,hp.1.1.le,hp.1.2.le⟩]
    rfl
  rw [hv]
  exact (hasDerivAt_higherAngularRadialSum hS hα0 q _ hp.1).congr_of_eventuallyEq he

theorem hasDerivAt_higherInteriorHeightLift_angular {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (p : ℝ × ℝ) :
    HasDerivAt (fun y => higherInteriorHeightLift hS q (p.1,y)) (higherInteriorAngularLift hS hα0 q p) p.2 := by
  change HasDerivAt (fun y : ℝ => higherAngularSum (show 0 ≤ S by linarith) q
      (projIcc (-S) S (by linarith) p.1,(y : AddCircle (2*Real.pi))))
    (higherAngularTangentialDerivativeSum (show 0 ≤ S by linarith) q
      (projIcc (-S) S (by linarith) p.1,(p.2 : AddCircle (2*Real.pi)))) p.2
  exact hasDerivAt_higherAngularTangentialSum (show 0 < S by linarith) hα0 q _ p.2

theorem hasDerivAt_higherInteriorRadialLift_radial {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (p : ℝ × ℝ) (hp : p ∈ Ioo (-S) S ×ˢ univ) :
    HasDerivAt (fun x => higherInteriorRadialLift hS hα0 q (x,p.2)) (higherInteriorRRLift hS hα0 hα1 q p) p.1 := by
  obtain ⟨δ,hδ,hδS,hroom⟩ := exists_neck_interior_margin (show 0 < S by linarith) hp.1
  have h := hasDerivAt_higherRadialDerivativeValue_interior hS hδ hδS hroom hα0 hα1 q (p.2 : AddCircle (2*Real.pi))
  simpa only [higherInteriorRadialLift,higherInteriorRRLift,higherInteriorGlobalFlatSource] using! h

theorem hasDerivAt_higherInteriorRadialLift_angular {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (p : ℝ × ℝ) (hp : p ∈ Ioo (-S) S ×ˢ univ) :
    HasDerivAt (fun y => higherInteriorRadialLift hS hα0 q (p.1,y)) (higherInteriorMixedLift hS hα0 hα1 q p) p.2 := by
  obtain ⟨δ,hδ,hδS,hroom⟩ := exists_neck_interior_margin (show 0 < S by linarith) hp.1
  change HasDerivAt (fun y : ℝ => higherAngularRadialDerivativeSum (show 0 ≤ S by linarith) q
      (projIcc (-S) S (by linarith) p.1,(y : AddCircle (2*Real.pi))))
    (globalFlatInteriorMixedContribution S (higherInteriorGlobalFlatSource hS hα0 hα1 q) p.1 (p.2 : AddCircle (2*Real.pi))) p.2
  rw [projIcc_of_mem _ ⟨hp.1.1.le,hp.1.2.le⟩]
  exact hasDerivAt_higherRadialDerivative_angular hS hδ hα0 hα1 q ⟨p.1,hp.1.1.le,hp.1.2.le⟩ ⟨hroom.1.le,hroom.2.le⟩ p.2

theorem hasDerivAt_higherInteriorAngularLift_radial {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (p : ℝ × ℝ) (hp : p ∈ Ioo (-S) S ×ˢ univ) :
    HasDerivAt (fun x => higherInteriorAngularLift hS hα0 q (x,p.2)) (higherInteriorMixedLift hS hα0 hα1 q p) p.1 := by
  obtain ⟨δ,hδ,hδS,hroom⟩ := exists_neck_interior_margin (show 0 < S by linarith) hp.1
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (p.2 : AddCircle (2*Real.pi))
  have h := L.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_higherTangentialCircle_radial hS hδ hδS hroom hα0 hα1 q)
  simpa only [higherInteriorAngularLift,higherInteriorMixedLift,higherInteriorGlobalFlatSource,L,Function.comp_def] using! h

theorem hasDerivAt_higherInteriorAngularLift_angular {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (p : ℝ × ℝ) (hp : p ∈ Ioo (-S) S ×ˢ univ) :
    HasDerivAt (fun y => higherInteriorAngularLift hS hα0 q (p.1,y)) (higherInteriorAALift hS hα0 hα1 q p) p.2 := by
  obtain ⟨δ,hδ,hδS,hroom⟩ := exists_neck_interior_margin (show 0 < S by linarith) hp.1
  change HasDerivAt (fun y : ℝ => higherAngularTangentialDerivativeSum (show 0 ≤ S by linarith) q
      (projIcc (-S) S (by linarith) p.1,(y : AddCircle (2*Real.pi))))
    (globalFlatInteriorAngularContribution S (higherInteriorGlobalFlatSource hS hα0 hα1 q) p.1 (p.2 : AddCircle (2*Real.pi))) p.2
  rw [projIcc_of_mem _ ⟨hp.1.1.le,hp.1.2.le⟩]
  exact hasDerivAt_higherTangentialDerivative_interior hS hδ hα0 hα1 q ⟨p.1,hp.1.1.le,hp.1.2.le⟩ ⟨hroom.1.le,hroom.2.le⟩ p.2

end Steklov.Realization.Analytic.Neck
