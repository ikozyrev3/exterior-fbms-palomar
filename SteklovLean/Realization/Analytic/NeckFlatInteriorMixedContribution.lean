module

public import SteklovLean.Realization.Analytic.NeckFlatMixedBoundaryMoments
public import SteklovLean.Realization.Analytic.NeckHigherMixedGreenIdentification

@[expose] public section

/-! Genuine continuous mixed contribution with all original finite-neck higher and low moments. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_605d25df_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalFlatInteriorMixedContribution {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (s : ℝ) : C(AddCircle (2*Real.pi),ℝ) :=
  globalPoissonMixedDefectBochner q s-globalFlatMixedBoundaryCircle S q s

theorem continuous_globalFlatInteriorMixedContribution_strip {S δ : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α) :
    Continuous (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
      globalFlatInteriorMixedContribution S q p.1.val p.2) := by
  have he : (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
      globalFlatInteriorMixedContribution S q p.1.val p.2) =
      fun p => globalPoissonMixedDefectIntegral q p.1.val p.2-globalFlatMixedBoundaryCircle S q p.1.val p.2 := by
    funext p
    change globalPoissonMixedDefectBochner q p.1.val p.2 - _ = _
    rw [globalPoissonMixedDefectBochner_value hα0]
  rw [he]
  have hc := (continuous_globalPoissonMixedDefectIntegral hα0 q).comp
    (show Continuous (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) => (p.1.val,p.2)) by fun_prop)
  simpa only [Function.comp_def] using! hc.sub (continuous_globalFlatMixedBoundaryCircle_strip hS hδ q)

theorem higherFlatInteriorMixedContribution_moment {S δ s : ℝ}
    (hS : 1 ≤ S) (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
      (globalFlatInteriorMixedContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) s) =
      (if sine then -((k+2 : ℕ) : ℝ) else ((k+2 : ℕ) : ℝ))*
        (deriv (angularParticularMode (show 0 ≤ S by linarith) q (!sine) (k+2)) s/2) := by
  unfold globalFlatInteriorMixedContribution
  rw [map_sub,globalFlatMixedBoundaryCircle_moment hS hδ hs]
  have hsn : s ∈ Ioo (-S) S := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have h := higherMixedMoment_eq_integral_sub_boundary hS hsn hα0 hα1 q sine k
  simpa only [higherFlatMomentSource] using h.symm

theorem higherFlatInteriorMixedContribution_low_moment {S δ s : ℝ}
    (hS : 1 ≤ S) (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ)
      (globalFlatInteriorMixedContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) s) = 0 := by
  unfold globalFlatInteriorMixedContribution
  rw [map_sub,higherMixedBochner_low_moment hS hα0 hα1 q s sine n,
    globalFlatMixedBoundaryCircle_low_moment hS hδ hs,sub_self]

end Steklov.Realization.Analytic.Neck
