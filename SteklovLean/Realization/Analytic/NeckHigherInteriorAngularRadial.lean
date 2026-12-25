module

public import SteklovLean.Realization.Analytic.NeckCircleAngularDerivativeFromMoments
public import SteklovLean.Realization.Analytic.NeckFlatInteriorMixedContribution
public import SteklovLean.Realization.Analytic.NeckHigherRadialDerivativeMoments

@[expose] public section

/-! Genuine angular differentiation of the original first radial derivative. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_35edb699_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem higherRadialCircle_mixed_compatibility {S δ : ℝ} (hS : 1 ≤ S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (s : Icc (-S) S) (hs : s.val ∈ Icc (-S+δ) (S-δ)) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ)
      (globalFlatInteriorMixedContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) s.val) =
      (if sine then -(n : ℝ) else (n : ℝ))*continuousAngularMomentCLM (!sine) (n : ℤ)
        (higherRadialDerivativeCircle hS hα0 q s) := by
  by_cases hn : n < 2
  · rw [higherFlatInteriorMixedContribution_low_moment hS hδ hs hα0 hα1 q sine ⟨n,hn⟩,
      higherRadialDerivativeCircle_low_moment hS hα0 q s (!sine) ⟨n,hn⟩,mul_zero]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    rw [higherFlatInteriorMixedContribution_moment hS hδ hs hα0 hα1 q sine k,
      higherRadialDerivativeCircle_moment hS hα0 q s (!sine) k]

theorem hasDerivAt_higherRadialDerivative_angular {S δ : ℝ} (hS : 1 ≤ S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (s : Icc (-S) S) (hs : s.val ∈ Icc (-S+δ) (S-δ)) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => higherAngularRadialDerivativeSum (show 0 ≤ S by linarith) q
      (s,(x : AddCircle (2*Real.pi))))
      (globalFlatInteriorMixedContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) s.val
          (θ : AddCircle (2*Real.pi))) θ :=
  hasDerivAt_circleLift_of_moments _ _
    (fun sine n => higherRadialCircle_mixed_compatibility hS hδ hα0 hα1 q s hs sine n) θ


end Steklov.Realization.Analytic.Neck
