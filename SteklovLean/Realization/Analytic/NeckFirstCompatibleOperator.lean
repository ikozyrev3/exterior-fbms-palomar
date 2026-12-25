module

public import SteklovLean.Realization.Analytic.NeckC2HolderJetExt
public import SteklovLean.Realization.Analytic.NeckFirstHolderJet

@[expose] public section

/-! # The genuine first-harmonic end solver as a uniformly bounded compatible operator -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface
local instance localInstance_ff53d8e5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


def firstEndCompatibleLinear (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (sine : Bool) :
    (ℝ × ℝ) →ₗ[ℝ] NeckC2HolderJet (zero_le_one.trans (firstDNThreshold_one_le.trans hS)) α where
  toFun p := firstEndCompatibleJet χ hS hα1 p.1 p.2 sine
  map_add' p q := by
    apply neckC2HolderJet_ext_value (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS))
    intro x
    change firstEndSolution χ S (p.1+q.1) (p.2+q.2) x.1.val*realAngularMode (2 * Real.pi) sine 1 x.2 =
      firstEndSolution χ S p.1 p.2 x.1.val*realAngularMode (2 * Real.pi) sine 1 x.2 +
      firstEndSolution χ S q.1 q.2 x.1.val*realAngularMode (2 * Real.pi) sine 1 x.2
    unfold firstEndSolution firstEndCoefficient firstEndOddCoefficient
    ring
  map_smul' c p := by
    apply neckC2HolderJet_ext_value (lt_of_lt_of_le zero_lt_one (firstDNThreshold_one_le.trans hS))
    intro x
    change firstEndSolution χ S (c*p.1) (c*p.2) x.1.val*realAngularMode (2 * Real.pi) sine 1 x.2 =
      c*(firstEndSolution χ S p.1 p.2 x.1.val*realAngularMode (2 * Real.pi) sine 1 x.2)
    unfold firstEndSolution firstEndCoefficient firstEndOddCoefficient
    ring

theorem norm_firstEndCompatibleLinear_apply_le (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (sine : Bool) (p : ℝ × ℝ) :
    ‖firstEndCompatibleLinear χ hS hα1 sine p‖ ≤ 12*firstEndC3UniformConstant χ*‖p‖ := by
  apply (norm_firstEndCompatibleJet_le χ hS hα1 p.1 p.2 sine).trans
  have hf : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hg : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
  have h := mul_le_mul_of_nonneg_left (add_le_add hf hg)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (firstEndC3UniformConstant_nonneg χ))
  nlinarith

def firstEndCompatibleCLM (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (sine : Bool) :
    (ℝ × ℝ) →L[ℝ] NeckC2HolderJet (zero_le_one.trans (firstDNThreshold_one_le.trans hS)) α :=
  (firstEndCompatibleLinear χ hS hα1 sine).mkContinuous (12*firstEndC3UniformConstant χ)
    (norm_firstEndCompatibleLinear_apply_le χ hS hα1 sine)


end Steklov.Realization.Analytic.Neck
