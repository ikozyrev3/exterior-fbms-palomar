module

public import SteklovLean.Realization.Analytic.FilledHomogeneousQuotient
public import SteklovLean.Realization.Analytic.FilledWeightedEndLinearReadings

@[expose] public section

/-! Undoing Omega conjugation is linear in the actual complete correction
pair. Evaluation is bounded; the bound keeps the point-dependent Omega. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
section
variable {d δ : ℝ} {α : ℝ≥0} (hd : d≤1/2) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1)

def filledNativeQuotientCorrectionLinearMap :
    (ℝ×FilledC2HolderJet (filledDoublingA d) α) →ₗ[ℝ]
      (FilledCylinder (filledDoublingA d)→ℝ) where
  toFun z := filledNativeQuotientCorrection hd hα1 hδ hδ1 z.1 z.2
  map_add' z w := by
    funext p
    change filledNativeQuotientCorrection hd hα1 hδ hδ1 (z.1+w.1) (z.2+w.2) p=
      filledNativeQuotientCorrection hd hα1 hδ hδ1 z.1 z.2 p+
        filledNativeQuotientCorrection hd hα1 hδ hδ1 w.1 w.2 p
    simp only [filledNativeQuotientCorrection,filledCylinderEndC2Jet_value,filledC2HolderJet_values_add]
    ring
  map_smul' c z := by
    funext p
    change filledNativeQuotientCorrection hd hα1 hδ hδ1 (c*z.1) (c • z.2) p=c*filledNativeQuotientCorrection hd hα1 hδ hδ1 z.1 z.2 p
    simp only [filledNativeQuotientCorrection,filledCylinderEndC2Jet_value,filledC2HolderJet_values_smul]
    ring

theorem abs_filledNativeQuotientCorrection_pair_norm_le
    (z : ℝ×FilledC2HolderJet (filledDoublingA d) α)
    (p : FilledCylinder (filledDoublingA d)) :
    |filledNativeQuotientCorrection hd hα1 hδ hδ1 z.1 z.2 p|≤
      (2*|filledDoublingArticleOmega d (p.1.val,0)|)*‖z‖ := by
  have ht : 0≤p.1.val := (filledDoublingA_nonneg hd).trans p.1.property
  have he : Real.exp (-δ*p.1.val)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hU : |values (z.2.val 0) p|≤‖z.2‖ :=
    (abs_values_le_norm _ _).trans (norm_le_pi_norm z.2.val 0)
  have hz1 : |z.1|≤‖z‖ := norm_fst_le z
  have hz2 : ‖z.2‖≤‖z‖ := norm_snd_le z
  rw [filledNativeQuotientCorrection,filledCylinderEndC2Jet_value,abs_mul]
  calc
    _ ≤ |filledDoublingArticleOmega d (p.1.val,0)| *
        (|z.1|+|Real.exp (-δ*p.1.val)*values (z.2.val 0) p|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ |filledDoublingArticleOmega d (p.1.val,0)| *(|z.1|+‖z.2‖) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply add_le_add le_rfl
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left (norm_nonneg _) he)
    _ ≤ |filledDoublingArticleOmega d (p.1.val,0)| *(2*‖z‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := by ring

def filledNativeQuotientCorrectionEvalCLM (p : FilledCylinder (filledDoublingA d)) :
    (ℝ×FilledC2HolderJet (filledDoublingA d) α) →L[ℝ] ℝ :=
  ((LinearMap.proj p).comp (filledNativeQuotientCorrectionLinearMap hd hα1 hδ hδ1)).mkContinuous
    (2*|filledDoublingArticleOmega d (p.1.val,0)|)
    (fun z ↦ abs_filledNativeQuotientCorrection_pair_norm_le hd hα1 hδ hδ1 z p)

end
end Steklov.Realization.Analytic
