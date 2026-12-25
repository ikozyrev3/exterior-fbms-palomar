module

public import SteklovLean.Realization.Analytic.NeckFlatInteriorRadialContribution
public import SteklovLean.Realization.Analytic.NeckHigherRadialDerivativeMoments

@[expose] public section

/-! Genuine constant continuations used only to express local Banach-valued derivatives. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_0b0b4cf5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalFlatInteriorRadialContinuation {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ) (hδS : δ ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (q : Source GlobalAngularCylinder α) (s : ℝ) :
    C(AddCircle (2*Real.pi),ℝ) :=
  (⟨fun p => globalFlatInteriorRadialContribution S q p.1.val p.2,
    continuous_globalFlatInteriorRadialContribution_strip hS hδ hα0 q⟩ :
      C(Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi),ℝ)).curry
    (projIcc (-S+δ) (S-δ) (by linarith) s)

theorem continuous_globalFlatInteriorRadialContinuation {S δ : ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hδS : δ ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) :
    Continuous (globalFlatInteriorRadialContinuation hS hδ hδS hα0 q) := by
  let F : C(Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi),ℝ) :=
    ⟨_,continuous_globalFlatInteriorRadialContribution_strip hS hδ hα0 q⟩
  exact F.curry.continuous.comp continuous_projIcc

theorem globalFlatInteriorRadialContinuation_on_strip {S δ s : ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hδS : δ ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (q : Source GlobalAngularCylinder α) (hs : s ∈ Icc (-S+δ) (S-δ)) :
    globalFlatInteriorRadialContinuation hS hδ hδS hα0 q s = globalFlatInteriorRadialContribution S q s := by
  ext θ
  change globalFlatInteriorRadialContribution S q (projIcc (-S+δ) (S-δ) (by linarith) s).val θ = _
  rw [projIcc_of_mem _ hs]

def continuedHigherRadialDerivativeCircle {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : ℝ) : C(AddCircle (2*Real.pi),ℝ) :=
  higherRadialDerivativeCircle hS hα0 q (projIcc (-S) S (by linarith) s)

theorem continuedHigherRadialDerivativeCircle_on_neck {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) (s : Icc (-S) S) :
    continuedHigherRadialDerivativeCircle hS hα0 q s.val = higherRadialDerivativeCircle hS hα0 q s := by
  unfold continuedHigherRadialDerivativeCircle
  rw [projIcc_of_mem _ s.property]

end Steklov.Realization.Analytic.Neck
