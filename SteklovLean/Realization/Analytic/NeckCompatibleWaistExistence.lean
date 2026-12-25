module

public import SteklovLean.Realization.Analytic.NeckCompatibleCanonicalEquation

@[expose] public section

/-! Genuine constant-mode waist gauges of the constructed compatible solution. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set Filter

theorem neckC2HolderJet_zero_radial_moment_waist_of_mean_zero
    {S : ℝ} {hS0 : 0 ≤ S} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS0 α)
    (hmean : ∀ t : Icc (-S) S,
      angularMoment (2 * Real.pi) (fun θ => values U.val.1 (t, θ)) false 0 = 0) :
    neckMomentContinuation hS0 U.val.2.1 false 0 0 = 0 := by
  have hd := neckC2HolderJet_moment_first U false 0
    (show (0 : ℝ) ∈ Ioo (-S) S by constructor <;> linarith)
  have hz : HasDerivAt (neckMomentContinuation hS0 U.val.1 false 0) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -S < (0 : ℝ) by linarith) hS] with t ht
    rw [neckMomentContinuation_on_interval hS0 U.val.1 false 0 ⟨t, ht.1.le, ht.2.le⟩]
    exact hmean ⟨t, ht.1.le, ht.2.le⟩
  exact hd.unique hz

theorem nonconstantCompatibleCLM_zero_waist_gauges (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (f g : CircleC2Jet α) :
    neckMomentContinuation (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
      (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.1 false 0 0 = 0 ∧
    neckMomentContinuation (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
      (nonconstantCompatibleCLM χ hS hα0 hα1 (f,g)).val.2.1 false 0 0 = 0 := by
  constructor
  · let z : Icc (-S) S := ⟨0, by linarith [firstDNThreshold_one_le.trans hS],
      zero_le_one.trans (firstDNThreshold_one_le.trans hS)⟩
    rw [neckMomentContinuation_on_interval _ _ false 0 z]
    exact nonconstantCompatibleCLM_mean_zero χ hS hα0 hα1 f g z
  · exact neckC2HolderJet_zero_radial_moment_waist_of_mean_zero
      (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS)) _
      (nonconstantCompatibleCLM_mean_zero χ hS hα0 hα1 f g)

end Steklov.Realization.Analytic.Neck
