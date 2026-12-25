module

public import SteklovLean.Realization.Analytic.Holder.Source
public import SteklovLean.Realization.Analytic.NeckFirstFinite

@[expose] public section

/-! # The normalized first-mode coefficient as a bounded linear functional
All integrals use the actual collar continuation and normalized core profile.
The cutoff is the named input interface; integrability and denominator
nonvanishing are proved in the preceding modules, not assumed here.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

theorem firstPairing_collar_add {S : ℝ} (hS : 0 ≤ S) {q r : Set.Icc (-S) S → ℝ}
    (hq : Continuous q) (hr : Continuous r) :
    firstPairing (collarSource hS (fun x => q x + r x)) =
      firstPairing (collarSource hS q) + firstPairing (collarSource hS r) := by
  have heq : (fun t => firstField t * collarSource hS (fun x => q x + r x) t) =
      fun t => firstField t * collarSource hS q t + firstField t * collarSource hS r t := by
    funext t
    change firstField t * (collarCutoff S t * (q _ + r _)) =
      firstField t * (collarCutoff S t * q _) + firstField t * (collarCutoff S t * r _)
    ring
  unfold firstPairing
  rw [heq, MeasureTheory.integral_add (integrable_firstField_collarSource hS hq)
    (integrable_firstField_collarSource hS hr)]

theorem firstPairing_collar_const_mul {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) (c : ℝ) :
    firstPairing (collarSource hS (fun x => c * q x)) = c * firstPairing (collarSource hS q) := by
  have heq : (fun t => firstField t * collarSource hS (fun x => c * q x) t) =
      fun t => c * (firstField t * collarSource hS q t) := by
    funext t
    change firstField t * (collarCutoff S t * (c * q _)) = c * (firstField t * (collarCutoff S t * q _))
    ring
  unfold firstPairing
  rw [heq, MeasureTheory.integral_const_mul]

theorem finiteFirstCoefficient_add (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S)
    {q r : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hr : Continuous r) :
    finiteFirstCoefficient χ hS (fun x => q x + r x) =
      finiteFirstCoefficient χ hS q + finiteFirstCoefficient χ hS r := by
  unfold finiteFirstCoefficient firstSourceCoefficient
  rw [firstPairing_collar_add hS hq hr]
  ring

theorem finiteFirstCoefficient_const_mul (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S)
    (q : Set.Icc (-S) S → ℝ) (c : ℝ) :
    finiteFirstCoefficient χ hS (fun x => c * q x) = c * finiteFirstCoefficient χ hS q := by
  unfold finiteFirstCoefficient firstSourceCoefficient
  rw [firstPairing_collar_const_mul]
  ring

theorem finiteFirstCorrected_add (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S)
    {q r : Set.Icc (-S) S → ℝ} (hq : Continuous q) (hr : Continuous r) (t : ℝ) :
    finiteFirstCorrected χ hS (fun x => q x + r x) t =
      finiteFirstCorrected χ hS q t + finiteFirstCorrected χ hS r t := by
  have hc := finiteFirstCoefficient_add χ hS hq hr
  change collarSource hS (fun x => q x + r x) t +
    finiteFirstCoefficient χ hS (fun x => q x + r x) * fullCoreSource χ t = _
  rw [hc]
  change collarCutoff S t * (q _ + r _) + (_ + _) * fullCoreSource χ t =
    (collarCutoff S t * q _ + _ * fullCoreSource χ t) +
      (collarCutoff S t * r _ + _ * fullCoreSource χ t)
  dsimp [finiteFirstCoefficient]
  ring

theorem finiteFirstCorrected_const_mul (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S)
    (q : Set.Icc (-S) S → ℝ) (c t : ℝ) :
    finiteFirstCorrected χ hS (fun x => c * q x) t = c * finiteFirstCorrected χ hS q t := by
  have hc := finiteFirstCoefficient_const_mul χ hS q c
  change collarSource hS (fun x => c * q x) t +
    finiteFirstCoefficient χ hS (fun x => c * q x) * fullCoreSource χ t = _
  rw [hc]
  change collarCutoff S t * (c * q _) + (c * _) * fullCoreSource χ t =
    c * (collarCutoff S t * q _ + _ * fullCoreSource χ t)
  dsimp [finiteFirstCoefficient]
  ring


def firstCoefficientLinear (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S) (α : NNReal) :
    Source (Set.Icc (-S) S) α →ₗ[ℝ] ℝ where
  toFun q := finiteFirstCoefficient χ hS (values q)
  map_add' q r := finiteFirstCoefficient_add χ hS (values q).continuous (values r).continuous
  map_smul' c q := finiteFirstCoefficient_const_mul χ hS (values q) c

def firstCoefficientCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S) (α : NNReal) :
    Source (Set.Icc (-S) S) α →L[ℝ] ℝ :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Source (Set.Icc (-S) S) α) (F := ℝ)
    (firstCoefficientLinear χ hS α) (4 * Real.pi)
    (fun q => abs_finiteFirstCoefficient_le χ hS (norm_nonneg q) (values q).continuous (abs_values_le_norm q))

@[simp] theorem firstCoefficientCLM_apply (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S)
    (α : NNReal) (q : Source (Set.Icc (-S) S) α) :
    firstCoefficientCLM χ hS α q = finiteFirstCoefficient χ hS (values q) := rfl


end Steklov.Realization.Analytic.Neck
