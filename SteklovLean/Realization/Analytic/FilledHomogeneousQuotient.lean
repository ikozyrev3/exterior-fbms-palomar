module

public import SteklovLean.Realization.Analytic.FilledPeriodizedHomogeneousSeed

@[expose] public section

/-! The actual correction and homogeneous candidate on the filled angular
quotient, with exact representative readings. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledNativeQuotientCorrection {d δ : ℝ} {α : ℝ≥0}
    (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (p : FilledCylinder (filledDoublingA d)) : ℝ :=
  filledDoublingArticleOmega d (p.1.val,0)*
    values ((filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U).val 0) p

theorem filledNativeQuotientCorrection_real {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (t : Ici (filledDoublingA d)) (θ : ℝ) :
    filledNativeQuotientCorrection hd hα1 hδ hδ1 C U (t,(θ : AddCircle (2*Real.pi)))=
      filledNativeOmegaCorrection hd hα1 hδ hδ1 C U (t.val,θ) := by
  unfold filledNativeQuotientCorrection filledNativeOmegaCorrection filledUnitCoordinateLift
  rw [filledDoublingArticleOmega_angle_independent hd0 hd t.val 0 θ]
  have hr : halfLineRetraction (filledDoublingA d) t.val=t := Subtype.ext (halfLineRetraction_eq t.property)
  simp only [zero_add,hr]


def filledHomogeneousQuotient {d δ : ℝ} {α : ℝ≥0}
    (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (θ0 R : ℝ) (f : CircleC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (p : FilledCylinder (filledDoublingA d)) : ℝ :=
  filledPhysicalQuotientSeed t0 θ0 R f p-filledNativeQuotientCorrection hd hα1 hδ hδ1 C U p

theorem filledHomogeneousQuotient_real {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t0 t : Ici (filledDoublingA d)) (θ0 R θ : ℝ) (f : CircleC2Jet α)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) :
    filledHomogeneousQuotient hd hα1 hδ hδ1 t0 θ0 R f C U (t,(θ : AddCircle (2*Real.pi)))=
      filledPeriodizedHomogeneousSeed hd hα1 hδ hδ1 t0 θ0 R f C U (t.val,θ) := by
  unfold filledHomogeneousQuotient filledPeriodizedHomogeneousSeed
  rw [filledPhysicalQuotientSeed_real,filledNativeQuotientCorrection_real hd0]

end Steklov.Realization.Analytic
