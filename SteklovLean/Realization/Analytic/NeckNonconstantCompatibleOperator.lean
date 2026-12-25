module

public import SteklovLean.Realization.Analytic.NeckCircleC2HighSpectrum
public import SteklovLean.Realization.Analytic.NeckFiniteHigherIdentification
public import SteklovLean.Realization.Analytic.NeckFiniteHigherRegularity

@[expose] public section

/-! # The full original nonconstant neck solution in the complete compatible Holder carrier -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_bed62a45_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleC2HighPairCLM {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] (CircleC2Jet α × CircleC2Jet α) :=
  (circleC2HighCLM hα1).prodMap (circleC2HighCLM hα1)

theorem norm_circleC2HighPairCLM_apply_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (p : CircleC2Jet α × CircleC2Jet α) : ‖circleC2HighPairCLM hα1 p‖ ≤ 10*‖p‖ := by
  change max ‖circleC2HighCLM hα1 p.1‖ ‖circleC2HighCLM hα1 p.2‖ ≤ _
  exact max_le
    ((norm_circleC2HighCLM_apply_le hα1 p.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (by norm_num)))
    ((norm_circleC2HighCLM_apply_le hα1 p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (by norm_num)))

def higherBoundaryCompatibleCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α :=
  (finiteHigherPoissonAssemblyCLM hS hα0 hα1).comp (circleC2HighPairCLM hα1.le)

theorem higherBoundaryCompatibleCLM_value {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α) (p : AngularCylinder S) :
    values (higherBoundaryCompatibleCLM hS hα0 hα1 (f,g)).val.1 p = homogeneousHigherSumAll S f g p := by
  rw [show values (higherBoundaryCompatibleCLM hS hα0 hα1 (f,g)).val.1 p =
    values (finiteHigherPoissonAssemblyCLM hS hα0 hα1 (circleC2HighCLM hα1.le f,circleC2HighCLM hα1.le g)).val.1 p from rfl]
  rw [finiteHigherPoissonAssemblyCLM_value hS hα0 hα1 _ _
    (circleC2HighCLM_mem_higher hα1.le f) (circleC2HighCLM_mem_higher hα1.le g),
    homogeneousHigherSumAll_highProjection]

theorem norm_higherBoundaryCompatibleCLM_apply_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (p : CircleC2Jet α × CircleC2Jet α) :
    ‖higherBoundaryCompatibleCLM hS hα0 hα1 p‖ ≤ 10*finiteHigherPoissonBound α*‖p‖ := by
  have hc : 0 ≤ finiteHigherPoissonBound α :=
    (norm_nonneg (finiteHigherPoissonAssemblyCLM hS hα0 hα1)).trans (norm_finiteHigherPoissonAssemblyCLM_le hS hα0 hα1)
  calc
    _ ≤ finiteHigherPoissonBound α*‖circleC2HighPairCLM hα1.le p‖ :=
      norm_finiteHigherPoissonAssembly_apply_le hS hα0 hα1 _ _
    _ ≤ finiteHigherPoissonBound α*(10*‖p‖) := mul_le_mul_of_nonneg_left (norm_circleC2HighPairCLM_apply_le hα1.le p) hc
    _ = _ := by ring

def nonconstantCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] NeckC2HolderJet (zero_le_one.trans (firstDNThreshold_one_le.trans hS)) α :=
  firstBoundaryCompatibleCLM χ hS hα1.le + higherBoundaryCompatibleCLM (firstDNThreshold_one_le.trans hS) hα0 hα1

theorem nonconstantCompatibleCLM_value (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (f g : CircleC2Jet α) (p : AngularCylinder S) :
    values (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1 p = nonconstantDirichletHeight χ S f g p := by
  change values (firstBoundaryCompatibleCLM χ hS hα1.le (f,g)).val.1 p +
    values (higherBoundaryCompatibleCLM (firstDNThreshold_one_le.trans hS) hα0 hα1 (f,g)).val.1 p =
    (firstDirichletClassicalField χ S f g).value (p.1.val,p.2)+homogeneousHigherSumAll S f g p
  rw [firstBoundaryCompatibleCLM_value,higherBoundaryCompatibleCLM_value]

def nonconstantCompatibleBound (χ : ForceProfileCutoff) (α : ℝ≥0) : ℝ :=
  48*firstEndC3UniformConstant χ+10*finiteHigherPoissonBound α

theorem norm_nonconstantCompatibleCLM_apply_le (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (p : CircleC2Jet α × CircleC2Jet α) :
    ‖nonconstantCompatibleCLM χ hS hα0 hα1 p‖ ≤ nonconstantCompatibleBound χ α*‖p‖ := by
  calc
    _ ≤ ‖firstBoundaryCompatibleCLM χ hS hα1.le p‖+
        ‖higherBoundaryCompatibleCLM (firstDNThreshold_one_le.trans hS) hα0 hα1 p‖ := norm_add_le _ _
    _ ≤ 48*firstEndC3UniformConstant χ*‖p‖+10*finiteHigherPoissonBound α*‖p‖ :=
      add_le_add (norm_firstBoundaryCompatibleCLM_apply_le χ hS hα1.le p)
        (norm_higherBoundaryCompatibleCLM_apply_le (firstDNThreshold_one_le.trans hS) hα0 hα1 p)
    _ = _ := by unfold nonconstantCompatibleBound; ring

theorem norm_nonconstantCompatibleCLM_le (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ‖nonconstantCompatibleCLM χ hS hα0 hα1‖ ≤ nonconstantCompatibleBound χ α := by
  have hh : 0 ≤ finiteHigherPoissonBound α :=
    (norm_nonneg (finiteHigherPoissonAssemblyCLM (firstDNThreshold_one_le.trans hS) hα0 hα1)).trans
      (norm_finiteHigherPoissonAssemblyCLM_le (firstDNThreshold_one_le.trans hS) hα0 hα1)
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    unfold nonconstantCompatibleBound
    positivity [firstEndC3UniformConstant_nonneg χ])
  exact norm_nonconstantCompatibleCLM_apply_le χ hS hα0 hα1

end Steklov.Realization.Analytic.Neck
