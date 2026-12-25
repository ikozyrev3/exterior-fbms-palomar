module

public import SteklovLean.Realization.Analytic.NeckCircleAngularDerivativeFromMoments
public import SteklovLean.Realization.Analytic.NeckFlatInteriorAngularContribution
public import SteklovLean.Realization.Analytic.NeckHigherTangentialDerivativeMoments

@[expose] public section

/-! The original higher height has genuine angular second derivatives and the actual interior PDE. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_114b0719_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem higherTangentialDerivativeCircle_compatibility {S δ : ℝ} (hS : 1 ≤ S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (s : Icc (-S) S) (hs : s.val ∈ Icc (-S+δ) (S-δ)) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ)
      (globalFlatInteriorAngularContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) s.val) =
      (if sine then -(n : ℝ) else (n : ℝ))*continuousAngularMomentCLM (!sine) (n : ℤ)
        (higherTangentialDerivativeCircle hS hα0 q s) := by
  by_cases hn : n < 2
  · rw [higherFlatInteriorAngularContribution_low_moment hS hδ hs hα0 hα1 q sine ⟨n,hn⟩,
      higherTangentialDerivativeCircle_low_moment hS hα0 q s (!sine) ⟨n,hn⟩,mul_zero]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    rw [higherFlatInteriorAngularContribution_moment hS hδ hs hα0 hα1 q sine k,
      higherTangentialDerivativeCircle_moment hS hα0 q s (!sine) k]
    cases sine <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem hasDerivAt_higherTangentialDerivative_interior {S δ : ℝ} (hS : 1 ≤ S) (hδ : 0 < δ)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (q : AngularSource S α)
    (s : Icc (-S) S) (hs : s.val ∈ Icc (-S+δ) (S-δ)) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => higherAngularTangentialDerivativeSum (show 0 ≤ S by linarith) q
      (s,(x : AddCircle (2*Real.pi))))
      (globalFlatInteriorAngularContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α (higherAngularFlatSource hS hα0 hα1 q)) s.val
          (θ : AddCircle (2*Real.pi))) θ :=
  hasDerivAt_circleLift_of_moments _ _
    (fun sine n => higherTangentialDerivativeCircle_compatibility hS hδ hα0 hα1 q s hs sine n) θ


end Steklov.Realization.Analytic.Neck
