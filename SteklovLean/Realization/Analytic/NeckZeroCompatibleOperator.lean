module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SteklovLean.Realization.Analytic.NeckC2NormalTrace
public import SteklovLean.Realization.Analytic.NeckCompatibleMomentEquation
public import SteklovLean.Realization.Analytic.NeckRadialCompatibleLift
public import SteklovLean.Realization.Analytic.NeckZeroOperator

@[expose] public section

/-! Genuine compatible full-cylinder particular solution for the actual constant source mode. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def zeroModeCompatibleCLM {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    Source (Icc (-S) S) α →L[ℝ] NeckC2HolderJet hS.le α :=
  (neckRadialCompatibleCLM hS hα1).comp (zeroModeCLM hS α hα1)

@[simp] theorem zeroModeCompatibleCLM_value {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (q : Source (Icc (-S) S) α) (p : AngularCylinder S) :
    values (zeroModeCompatibleCLM hS hα1 q).val.1 p = finiteZeroSolution hS.le (values q) p.1.val := by
  change (zeroModeJet hS α hα1 q).val.1 p.1 = _
  have h := zeroModeJet_value hS α hα1 q p.1
  simpa only [jetFunction,intervalExtension_on_interval] using h

theorem norm_zeroModeCompatibleCLM_apply_le {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (q : Source (Icc (-S) S) α) :
    ‖zeroModeCompatibleCLM hS hα1 q‖ ≤ 2 * (1 + 16 * (1 + S)^2) * ‖q‖ := by
  apply (norm_neckRadialCompatibleJet_le hS.le hα1 (zeroModeJet hS α hα1 q)).trans
  exact (mul_le_mul_of_nonneg_left (norm_zeroModeJet_le hS α hα1 q) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)


theorem zeroModeCompatibleCLM_coordinate_equation {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (q : Source (Icc (-S) S) α)
    (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice (zeroModeCompatibleCLM hS hα1 q) t θ = values q t := by
  change values (zeroModeJet hS α hα1 q).val.2.2 t + 0 +
    (2 * neckPotential t.val) * (zeroModeJet hS α hα1 q).val.1 t = _
  simpa only [jetSecond,jetFunction,intervalExtension_on_interval,add_zero] using
    zeroModeJet_equation hS α hα1 q t

theorem zeroModeCompatibleCLM_waist {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (q : Source (Icc (-S) S) α)
    (θ : AddCircle (2 * Real.pi)) :
    values (zeroModeCompatibleCLM hS hα1 q).val.1 (⟨0,by linarith,hS.le⟩,θ) = 0 ∧
    values (zeroModeCompatibleCLM hS hα1 q).val.2.1 (⟨0,by linarith,hS.le⟩,θ) = 0 := by
  have h := zeroModeJet_waist hS α hα1 q
  change (zeroModeJet hS α hα1 q).val.1 ⟨0,by linarith,hS.le⟩ = 0 ∧
    (zeroModeJet hS α hα1 q).val.2.1 ⟨0,by linarith,hS.le⟩ = 0
  simpa only [jetFunction,jetFirst,intervalExtension,
    projIcc_of_mem _ (show (0 : ℝ) ∈ Icc (-S) S from ⟨by linarith,hS.le⟩)] using h

/-- Act on the actual angular mean of an arbitrary joint Hölder source. -/
def constantSourceCompatibleCLM {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    Source (AngularCylinder S) α →L[ℝ] NeckC2HolderJet hS.le α :=
  (zeroModeCompatibleCLM hS hα1).comp (neckAngularMomentSourceCLM S α false 0)

theorem constantSourceCompatibleCLM_coordinate_equation {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (q : Source (AngularCylinder S) α)
    (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice (constantSourceCompatibleCLM hS hα1 q) t θ =
      angularMoment (2 * Real.pi) (fun φ => values q (t,φ)) false 0 :=
  zeroModeCompatibleCLM_coordinate_equation hS hα1 _ t θ


theorem norm_constantSourceCompatibleCLM_apply_le {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (q : Source (AngularCylinder S) α) :
    ‖constantSourceCompatibleCLM hS hα1 q‖ ≤ 2 * (1 + 16 * (1 + S)^2) * ‖q‖ := by
  apply (norm_zeroModeCompatibleCLM_apply_le hS hα1
    (neckAngularMomentSourceCLM S α false 0 q)).trans
  have hm : ‖neckAngularMomentSourceCLM S α false 0 q‖ ≤ ‖q‖ :=
    norm_angularAverageSource_le AddCircle.haarAddCircle
      (realAngularMode (2 * Real.pi) false 0) (continuous_realAngularMode false 0)
      (abs_realAngularMode_le_one false 0) q
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem constantSourceCompatibleCLM_waist {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (q : Source (AngularCylinder S) α) (θ : AddCircle (2 * Real.pi)) :
    values (constantSourceCompatibleCLM hS hα1 q).val.1 (⟨0,by linarith,hS.le⟩,θ) = 0 ∧
    values (constantSourceCompatibleCLM hS hα1 q).val.2.1 (⟨0,by linarith,hS.le⟩,θ) = 0 :=
  zeroModeCompatibleCLM_waist hS hα1 _ θ


end Steklov.Realization.Analytic.Neck
