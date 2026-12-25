module

public import SteklovLean.Realization.Analytic.NeckCompatibleMomentEquation
public import SteklovLean.Realization.Analytic.NeckFirstOperator
public import SteklovLean.Realization.Analytic.NeckIntervalFirstModeLift

@[expose] public section

/-! Actual compatible inhomogeneous first-mode solution, with original source coefficient and gauge. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

def firstParticularCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (sine : Bool) :
    (Source (Icc (-S) S) α × ℝ) →L[ℝ] NeckC2HolderJet hS.le α :=
  (intervalFirstModeCompatibleCLM hS hα1 sine).comp (firstModeHeightCLM χ hS α hα1)

theorem norm_firstParticularCompatibleCLM_apply_le (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (sine : Bool) (x : Source (Icc (-S) S) α × ℝ) :
    ‖firstParticularCompatibleCLM χ hS hα1 sine x‖ ≤ 6 * firstModeOperatorBound χ S * ‖x‖ := by
  apply (norm_intervalFirstModeCompatibleJet_le hS.le hα1 (firstModeJet χ hS α hα1 x.1 x.2) sine).trans
  have h := mul_le_mul_of_nonneg_left
    ((norm_firstModeJet_le χ hS α hα1 x.1 x.2).trans (firstModeHolderBound_le_product χ hS.le x))
    (by norm_num : (0 : ℝ) ≤ 6)
  exact h.trans_eq (by ring)

theorem firstParticularCompatibleCLM_coordinate_equation (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (sine : Bool) (x : Source (Icc (-S) S) α × ℝ)
    (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice (firstParticularCompatibleCLM χ hS hα1 sine x) t θ -
      finiteFirstCoefficient χ hS.le (values x.1) * fullCoreSource χ t.val *
        realAngularMode (2 * Real.pi) sine 1 θ =
      values x.1 t * realAngularMode (2 * Real.pi) sine 1 θ := by
  let f := firstModeJet χ hS α hα1 x.1 x.2
  have h := congrArg (fun v : ℝ => v * realAngularMode (2 * Real.pi) sine 1 θ)
    (firstModeJet_equation χ hS α hα1 x.1 x.2 t)
  simp only [jetSecond,jetFunction,intervalExtension_on_interval] at h
  change values f.val.2.2 t * _ + (-1 : ℝ) * (f.val.1 t * _) +
    (2 * neckPotential t.val) * (f.val.1 t * _) - _ = _
  change (values f.val.2.2 t + (2 * neckPotential t.val - 1) * f.val.1 t -
    finiteFirstCoefficient χ hS.le (values x.1) * fullCoreSource χ t.val) * _ = _ at h
  nlinarith only [h]

theorem firstParticularCompatibleCLM_waist (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (sine : Bool) (x : Source (Icc (-S) S) α × ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    values (firstParticularCompatibleCLM χ hS hα1 sine x).val.1 (⟨0,by linarith,hS.le⟩,θ) =
      x.2 * realAngularMode (2 * Real.pi) sine 1 θ := by
  have h := firstModeJet_waist χ hS α hα1 x.1 x.2
  have h0 : (firstModeJet χ hS α hα1 x.1 x.2).val.1 ⟨0,by linarith,hS.le⟩ = x.2 := by
    simpa only [jetFunction,intervalExtension,
      projIcc_of_mem _ (show (0 : ℝ) ∈ Icc (-S) S from ⟨by linarith,hS.le⟩)] using h
  change (firstModeJet χ hS α hα1 x.1 x.2).val.1 ⟨0,by linarith,hS.le⟩ * _ = _
  rw [h0]


theorem firstParticularCompatibleCLM_source_coefficient_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : 0 < S) {α : ℝ≥0} (x : Source (Icc (-S) S) α × ℝ) :
    |finiteFirstCoefficient χ hS.le (values x.1)| ≤ 4 * Real.pi * ‖x‖ := by
  exact (abs_finiteFirstCoefficient_le χ hS.le (norm_nonneg x.1)
    (values x.1).continuous (abs_values_le_norm x.1)).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity))

end Steklov.Realization.Analytic.Neck
