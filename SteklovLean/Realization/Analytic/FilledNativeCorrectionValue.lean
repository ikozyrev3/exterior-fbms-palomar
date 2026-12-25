module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Analytic.FilledNativeOmegaCorrection

@[expose] public section

/-! Exact value and quantitative domination for the same Omega-conjugated
native correction on the closed true end, including its boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledNativeOmegaCorrection_value {d δ : ℝ} {α : ℝ≥0}
    (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (p : ℝ×ℝ)
    (hp : filledDoublingA d≤p.1) :
    filledNativeOmegaCorrection hd hα1 hδ hδ1 C U p=
      filledDoublingArticleOmega d p*
        filledWeightedEndValue δ C U ((⟨p.1,hp⟩ : Ici (filledDoublingA d)),(p.2 : AddCircle (2*Real.pi))) := by
  unfold filledNativeOmegaCorrection filledUnitCoordinateLift
  simp only [zero_add,filledCylinderEndC2Jet_value,halfLineRetraction_eq hp]
  have hr : halfLineRetraction (filledDoublingA d) p.1=(⟨p.1,hp⟩ : Ici (filledDoublingA d)) :=
    Subtype.ext (halfLineRetraction_eq hp)
  rw [hr]
  rfl


end Steklov.Realization.Analytic
