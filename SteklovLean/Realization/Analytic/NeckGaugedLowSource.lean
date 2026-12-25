module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.NeckLowSourceCompatible
public import SteklovLean.Realization.Analytic.NeckZeroGaugeCompatible

@[expose] public section

/-! Full low-source compatible solution with arbitrary constant and first waist data. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_a0f1dd57_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


def gaugedLowSourceCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    ((Source (AngularCylinder S) α × (ℝ × ℝ)) × (ℝ × ℝ)) →L[ℝ] NeckC2HolderJet hS.le α :=
  (lowSourceCompatibleCLM χ hS hα1).comp (ContinuousLinearMap.fst ℝ _ _) +
    (zeroGaugeCompatibleCLM hS hα1).comp (ContinuousLinearMap.snd ℝ _ _)

theorem gaugedLowSourceCompatibleCLM_coordinate_equation (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (x : (Source (AngularCylinder S) α × (ℝ × ℝ)) × (ℝ × ℝ))
    (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    neckCompatibleJacobiSlice (gaugedLowSourceCompatibleCLM χ hS hα1 x) t θ -
      fullCoreSource χ t.val * realCirclePair (2 * Real.pi) 1
        (jointFirstSourceCoefficient χ hS x.1.1 false) (jointFirstSourceCoefficient χ hS x.1.1 true) θ =
      neckLowSourceValue x.1.1 (t,θ) := by
  change neckCompatibleJacobiSlice
    (lowSourceCompatibleCLM χ hS hα1 x.1 + zeroGaugeCompatibleCLM hS hα1 x.2) t θ - _ = _
  rw [neckCompatibleJacobiSlice_add,zeroGaugeCompatibleCLM_coordinate_equation,add_zero]
  exact lowSourceCompatibleCLM_coordinate_equation χ hS hα1 x.1 t θ

theorem gaugedLowSourceCompatibleCLM_waist (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (x : (Source (AngularCylinder S) α × (ℝ × ℝ)) × (ℝ × ℝ)) (θ : AddCircle (2 * Real.pi)) :
    values (gaugedLowSourceCompatibleCLM χ hS hα1 x).val.1 (⟨0,by linarith,hS.le⟩,θ) =
      realCirclePair (2 * Real.pi) 1 x.1.2.1 x.1.2.2 θ + x.2.1 := by
  change values (lowSourceCompatibleCLM χ hS hα1 x.1).val.1 _ +
    values (zeroGaugeCompatibleCLM hS hα1 x.2).val.1 _ = _
  rw [lowSourceCompatibleCLM_waist,(zeroGaugeCompatibleCLM_waist hS hα1 x.2 θ).1]


theorem norm_gaugedLowSourceCompatibleCLM_apply_le (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (x : (Source (AngularCylinder S) α × (ℝ × ℝ)) × (ℝ × ℝ)) :
    ‖gaugedLowSourceCompatibleCLM χ hS hα1 x‖ ≤
      (2 * (1 + 16 * (1 + S)^2) + 24 * firstModeOperatorBound χ S + 32 * (1+S)) * ‖x‖ := by
  have hB := firstModeOperatorBound_nonneg χ hS.le
  have h0 := (norm_lowSourceCompatibleCLM_apply_le χ hS hα1 x.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le x)
      (by positivity : 0 ≤ 2 * (1 + 16 * (1 + S)^2) + 24 * firstModeOperatorBound χ S))
  have h1 := (norm_zeroGaugeCompatibleLinear_apply_le hS hα1 x.2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le x) (by positivity : 0 ≤ 32 * (1+S)))
  change ‖lowSourceCompatibleCLM χ hS hα1 x.1 + zeroGaugeCompatibleCLM hS hα1 x.2‖ ≤ _
  apply (norm_add_le _ _).trans
  change ‖lowSourceCompatibleCLM χ hS hα1 x.1‖ + ‖zeroGaugeCompatibleLinear hS hα1 x.2‖ ≤ _
  linarith only [h0,h1]


end Steklov.Realization.Analytic.Neck
