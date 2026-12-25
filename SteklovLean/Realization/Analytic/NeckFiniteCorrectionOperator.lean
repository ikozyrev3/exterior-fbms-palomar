module

public import SteklovLean.Realization.Analytic.NeckC2HolderJetReflection
public import SteklovLean.Realization.Analytic.NeckFiniteReflectionWeights
public import SteklovLean.Realization.Analytic.NeckWeightedCorrectionSeries

@[expose] public section

/-! # The genuine two-end finite-neck correction in complete compatible Hölder jets -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_2b233bf2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def finiteDiagonalCorrectionCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) : CircleC2Jet α →L[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α :=
  weightedRightCorrectionCLM (zero_le_one.trans hS) hα1 (fun k => modeFiniteDiagonalWeight ((k+2 : ℕ) : ℝ) S)
    (W := 2) (fun k => by
      rw [abs_of_nonneg (modeFiniteDiagonalWeight_nonneg (by exact_mod_cast (show 2 ≤ k+2 by omega)) (by linarith))]
      exact modeFiniteDiagonalWeight_le_two (by exact_mod_cast (show 2 ≤ k+2 by omega)) hS) sine

def finiteCrossCorrectionCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) : CircleC2Jet α →L[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α :=
  weightedRightCorrectionCLM (zero_le_one.trans hS) hα1 (fun k => modeFiniteCrossWeight ((k+2 : ℕ) : ℝ) S)
    (W := 1) (fun k => by
      rw [abs_of_nonneg (modeFiniteCrossWeight_nonneg (by exact_mod_cast (show 2 ≤ k+2 by omega)) (by linarith))]
      exact modeFiniteCrossWeight_le_one (by exact_mod_cast (show 2 ≤ k+2 by omega)) hS) sine

theorem norm_finiteDiagonalCorrectionCLM_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) : ‖finiteDiagonalCorrectionCLM hS hα1 sine‖ ≤ 2*poissonCorrectionJetBound α :=
  norm_weightedRightCorrectionCLM_le _ _ _ _ _

theorem norm_finiteCrossCorrectionCLM_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) : ‖finiteCrossCorrectionCLM hS hα1 sine‖ ≤ poissonCorrectionJetBound α := by
  simpa only [one_mul] using! (norm_weightedRightCorrectionCLM_le (zero_le_one.trans hS)
    hα1 (fun k => modeFiniteCrossWeight ((k+2 : ℕ) : ℝ) S)
    (W := 1) (fun k => by
      rw [abs_of_nonneg (modeFiniteCrossWeight_nonneg (by exact_mod_cast (show 2 ≤ k+2 by omega)) (by linarith))]
      exact modeFiniteCrossWeight_le_one (by exact_mod_cast (show 2 ≤ k+2 by omega)) hS) sine)

/-- The first input is the left end datum and the second is the right end datum. -/
def finitePoissonCorrectionCLM {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) : (CircleC2Jet α × CircleC2Jet α) →L[ℝ] NeckC2HolderJet (zero_le_one.trans hS) α :=
  let D := finiteDiagonalCorrectionCLM hS hα1 sine
  let C := finiteCrossCorrectionCLM hS hα1 sine
  (D.comp (ContinuousLinearMap.snd ℝ _ _)-C.comp (ContinuousLinearMap.fst ℝ _ _)) +
    (neckC2CompatibleReflectionCLM (zero_le_one.trans hS) α).comp
      (D.comp (ContinuousLinearMap.fst ℝ _ _)-C.comp (ContinuousLinearMap.snd ℝ _ _))

set_option maxHeartbeats 800000 in
theorem norm_finitePoissonCorrectionCLM_apply_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) (f g : CircleC2Jet α) :
    ‖finitePoissonCorrectionCLM hS hα1 sine (f,g)‖ ≤ 3*poissonCorrectionJetBound α*(‖f‖+‖g‖) := by
  let D := finiteDiagonalCorrectionCLM hS hα1 sine
  let C := finiteCrossCorrectionCLM hS hα1 sine
  have hD (u : CircleC2Jet α) : ‖D u‖ ≤ 2*poissonCorrectionJetBound α*‖u‖ :=
    (D.le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_finiteDiagonalCorrectionCLM_le hS hα1 sine) (norm_nonneg u))
  have hC (u : CircleC2Jet α) : ‖C u‖ ≤ poissonCorrectionJetBound α*‖u‖ :=
    (C.le_opNorm u).trans (mul_le_mul_of_nonneg_right (norm_finiteCrossCorrectionCLM_le hS hα1 sine) (norm_nonneg u))
  change ‖(D g-C f)+neckC2CompatibleReflectionCLM (zero_le_one.trans hS) α (D f-C g)‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_neckC2CompatibleReflectionCLM_apply]
  have ha := norm_sub_le (D g) (C f)
  have hb := norm_sub_le (D f) (C g)
  nlinarith [hD f,hD g,hC f,hC g]

theorem norm_finitePoissonCorrectionCLM_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (sine : Bool) : ‖finitePoissonCorrectionCLM hS hα1 sine‖ ≤ 6*poissonCorrectionJetBound α := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (poissonCorrectionJetBound_nonneg α))
  intro fg
  apply (norm_finitePoissonCorrectionCLM_apply_le hS hα1 sine fg.1 fg.2).trans
  have hf := norm_fst_le fg
  have hg := norm_snd_le fg
  have h := mul_le_mul_of_nonneg_left (add_le_add hf hg)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (poissonCorrectionJetBound_nonneg α))
  nlinarith

end Steklov.Realization.Analytic.Neck
