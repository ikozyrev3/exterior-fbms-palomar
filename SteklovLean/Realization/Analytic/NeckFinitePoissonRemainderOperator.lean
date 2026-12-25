module

public import SteklovLean.Realization.Analytic.NeckFinitePoissonRemainderWeights
public import SteklovLean.Realization.Analytic.NeckWeightedPoissonOperator

@[expose] public section

/-! # Both genuine weighted-exponential remainders assembled in complete compatible jets -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_a6097143_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def finiteDiagonalPoissonRemainderCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool) :
    CircleC2Jet α →L[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α :=
  weightedRightPoissonCLM hS hα0 hα1 (fun k => modeFiniteDiagonalWeight ((k+2 : ℕ) : ℝ) S-1)
    (W := 3) (by norm_num) (fun k => modeFiniteDiagonalWeight_sub_one_exp_bound
      (by exact_mod_cast (show 2 ≤ k+2 by omega)) hS) sine

def finiteCrossPoissonRemainderCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool) :
    CircleC2Jet α →L[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α :=
  weightedRightPoissonCLM hS hα0 hα1 (fun k => modeFiniteCrossWeight ((k+2 : ℕ) : ℝ) S)
    (W := 6) (by norm_num) (fun k => modeFiniteCrossWeight_exp_bound
      (by exact_mod_cast (show 2 ≤ k+2 by omega)) hS) sine

theorem norm_finiteDiagonalPoissonRemainderCLM_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool) :
    ‖finiteDiagonalPoissonRemainderCLM hS hα0 hα1 sine‖ ≤ 3*poissonExponentialRemainderBound α :=
  norm_weightedRightPoissonCLM_le _ _ _ _ _ _ _

theorem norm_finiteCrossPoissonRemainderCLM_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool) :
    ‖finiteCrossPoissonRemainderCLM hS hα0 hα1 sine‖ ≤ 6*poissonExponentialRemainderBound α :=
  norm_weightedRightPoissonCLM_le _ _ _ _ _ _ _

def finitePoissonRemainderCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool) :
    (CircleC2Jet α × CircleC2Jet α) →L[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α :=
  let D := finiteDiagonalPoissonRemainderCLM hS hα0 hα1 sine
  let C := finiteCrossPoissonRemainderCLM hS hα0 hα1 sine
  (D.comp (ContinuousLinearMap.snd ℝ _ _)-C.comp (ContinuousLinearMap.fst ℝ _ _)) +
    (neckC2CompatibleReflectionCLM (zero_le_one.trans hS) α).comp
      (D.comp (ContinuousLinearMap.fst ℝ _ _)-C.comp (ContinuousLinearMap.snd ℝ _ _))

set_option maxHeartbeats 800000 in
theorem norm_finitePoissonRemainderCLM_apply_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool) (f g : CircleC2Jet α) :
    ‖finitePoissonRemainderCLM hS hα0 hα1 sine (f,g)‖ ≤ 9*poissonExponentialRemainderBound α*(‖f‖+‖g‖) := by
  let D := finiteDiagonalPoissonRemainderCLM hS hα0 hα1 sine
  let C := finiteCrossPoissonRemainderCLM hS hα0 hα1 sine
  have hD (u : CircleC2Jet α) : ‖D u‖ ≤ 3*poissonExponentialRemainderBound α*‖u‖ :=
    (D.le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_finiteDiagonalPoissonRemainderCLM_le hS hα0 hα1 sine) (norm_nonneg u))
  have hC (u : CircleC2Jet α) : ‖C u‖ ≤ 6*poissonExponentialRemainderBound α*‖u‖ :=
    (C.le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_finiteCrossPoissonRemainderCLM_le hS hα0 hα1 sine) (norm_nonneg u))
  change ‖(D g-C f)+neckC2CompatibleReflectionCLM (zero_le_one.trans hS) α (D f-C g)‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_neckC2CompatibleReflectionCLM_apply]
  have ha := norm_sub_le (D g) (C f)
  have hb := norm_sub_le (D f) (C g)
  nlinarith [hD f,hD g,hC f,hC g]

theorem norm_finitePoissonRemainderCLM_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (sine : Bool) :
    ‖finitePoissonRemainderCLM hS hα0 hα1 sine‖ ≤ 18*poissonExponentialRemainderBound α := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by norm_num) (poissonExponentialRemainderBound_nonneg hα0 hα1))
  intro fg
  apply (norm_finitePoissonRemainderCLM_apply_le hS hα0 hα1 sine fg.1 fg.2).trans
  have h := mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le fg) (norm_snd_le fg))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (poissonExponentialRemainderBound_nonneg hα0 hα1))
  nlinarith

end Steklov.Realization.Analytic.Neck
