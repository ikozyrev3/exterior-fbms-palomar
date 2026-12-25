module

public import SteklovLean.Realization.Analytic.FilledC2JetProduct
public import SteklovLean.Realization.Analytic.FilledEndJetNorm
public import SteklovLean.Realization.Analytic.FilledNativeOmegaCorrection
public import SteklovLean.Realization.Analytic.FilledOmegaC2Jet

@[expose] public section

/-! The native Omega correction is an actual compatible product jet,
including its true first/second derivatives and the closed radial endpoint. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledNativeCorrectionC2Jet {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) : FilledC2HolderJet (filledDoublingA d) α :=
  filledC2JetProduct (filledOmegaC2Jet hd0 hd hα1)
    (filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U)

theorem filledNativeCorrectionC2Jet_value {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (p : ℝ×ℝ)
    (hp : filledDoublingA d≤p.1) :
    values ((filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U).val 0)
      (halfLineRetraction (filledDoublingA d) p.1,(p.2 : AddCircle (2*Real.pi)))=
        filledNativeOmegaCorrection hd hα1 hδ hδ1 C U p := by
  unfold filledNativeCorrectionC2Jet
  rw [filledC2JetProduct_value,
    filledOmegaC2Jet_value hd0 hd hα1 _ p.2,halfLineRetraction_eq hp]
  simp only [filledNativeOmegaCorrection,filledUnitCoordinateLift,zero_add]

theorem norm_filledNativeCorrectionC2Jet_le {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) :
    ‖filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U‖≤
      8*filledOmegaC2JetBound*(|C|+16*‖U‖) := by
  have hΩ := norm_filledOmegaC2Jet_le hd0 hd hα1
  have hΩ0 : 0≤filledOmegaC2JetBound := (norm_nonneg _).trans hΩ
  exact (norm_filledC2JetProduct_le _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hΩ (by norm_num : (0 : ℝ)≤8))
      (norm_filledCylinderEndC2Jet_le hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U)
      (norm_nonneg _) (by positivity))

end Steklov.Realization.Analytic
