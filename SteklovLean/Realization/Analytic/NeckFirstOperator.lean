module

public import SteklovLean.Realization.Analytic.NeckFirstBanach

@[expose] public section

/-! # The projected first-mode bounded linear solver
The input is the complete Hölder source on [-S,S] paired with a real waist
value. The output is the compatible interval jet paired with the actual
normalized correction coefficient. These remain scalar mode carriers.
-/

open scoped NNReal
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface


def firstModeOperatorBound (χ : ForceProfileCutoff) (S : ℝ) : ℝ :=
  1 + 4 * Real.pi * coreDerivativeBound χ +
    30 * (1 + S) * (2 + 4 * Real.pi * coreValueBound χ)

theorem firstModeOperatorBound_nonneg (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S) :
    0 ≤ firstModeOperatorBound χ S := by
  unfold firstModeOperatorBound
  positivity [coreValueBound_nonneg χ, coreDerivativeBound_nonneg χ]

theorem firstModeHolderBound_le_product (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S)
    {α : ℝ≥0} (x : Source (Interval (-S) S) α × ℝ) :
    firstModeHolderBound χ S ‖x.1‖ x.2 ≤ firstModeOperatorBound χ S * ‖x‖ := by
  have hq : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have hg : |x.2| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le x
  have hD : 0 ≤ 4 * Real.pi * coreDerivativeBound χ :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (coreDerivativeBound_nonneg χ)
  have hB : 0 ≤ 1 + 4 * Real.pi * coreValueBound χ :=
    add_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (coreValueBound_nonneg χ))
  have hL : 0 ≤ 30 * (1 + S) := by positivity
  have hd := mul_le_mul_of_nonneg_left hq hD
  have hb := mul_le_mul_of_nonneg_left hq hB
  have hl := mul_le_mul_of_nonneg_left (add_le_add hb hg) hL
  have hh := add_le_add (add_le_add hq hd) hl
  calc
    firstModeHolderBound χ S ‖x.1‖ x.2 = ‖x.1‖ +
        (4 * Real.pi * coreDerivativeBound χ) * ‖x.1‖ +
        (30 * (1 + S)) * ((1 + 4 * Real.pi * coreValueBound χ) * ‖x.1‖ + |x.2|) := by
      unfold firstModeHolderBound
      ring
    _ ≤ ‖x‖ + (4 * Real.pi * coreDerivativeBound χ) * ‖x‖ +
        (30 * (1 + S)) * ((1 + 4 * Real.pi * coreValueBound χ) * ‖x‖ + ‖x‖) := hh
    _ = firstModeOperatorBound χ S * ‖x‖ := by unfold firstModeOperatorBound; ring

def firstModeHeightLinear (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    (Source (Interval (-S) S) α × ℝ) →ₗ[ℝ] IntervalJet (show -S ≤ S by linarith) α where
  toFun x := firstModeJet χ hS α hα x.1 x.2
  map_add' x y := firstModeJet_add χ hS α hα x.1 y.1 x.2 y.2
  map_smul' c x := firstModeJet_smul χ hS α hα c x.1 x.2

def firstModeHeightCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) :
    (Source (Interval (-S) S) α × ℝ) →L[ℝ] IntervalJet (show -S ≤ S by linarith) α :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := Source (Interval (-S) S) α × ℝ) (F := IntervalJet (show -S ≤ S by linarith) α)
    (firstModeHeightLinear χ hS α hα) (firstModeOperatorBound χ S)
    (fun x => (norm_firstModeJet_le χ hS α hα x.1 x.2).trans
      (firstModeHolderBound_le_product χ hS.le x))

@[simp] theorem firstModeHeightCLM_apply (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    (α : ℝ≥0) (hα : (α : ℝ) ≤ 1) (x : Source (Interval (-S) S) α × ℝ) :
    firstModeHeightCLM χ hS α hα x = firstModeJet χ hS α hα x.1 x.2 := rfl


end Steklov.Realization.Analytic.Neck
