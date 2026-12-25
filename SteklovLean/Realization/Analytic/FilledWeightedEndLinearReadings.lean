module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedUniqueness

@[expose] public section

/-! Actual weighted value, classical Jacobi and Robin readings are linear
in the end constant and the COMPLETE compatible C2 jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem filledC2HolderJet_values_add {a : ℝ} {α : ℝ≥0}
    (U V : FilledC2HolderJet a α) (i : Fin 6) (p : FilledCylinder a) :
    values ((U+V).val i) p=values (U.val i) p+values (V.val i) p := rfl

theorem filledC2HolderJet_values_smul {a : ℝ} {α : ℝ≥0}
    (s : ℝ) (U : FilledC2HolderJet a α) (i : Fin 6) (p : FilledCylinder a) :
    values ((s • U).val i) p=s*values (U.val i) p := rfl

theorem filledWeightedEndValue_add {a : ℝ} {α : ℝ≥0} (δ C D : ℝ)
    (U V : FilledC2HolderJet a α) (p : FilledCylinder a) :
    filledWeightedEndValue δ (C+D) (U+V) p=
      filledWeightedEndValue δ C U p+filledWeightedEndValue δ D V p := by
  simp only [filledWeightedEndValue,filledC2HolderJet_values_add]
  ring

theorem filledWeightedEndValue_smul {a : ℝ} {α : ℝ≥0} (δ C s : ℝ)
    (U : FilledC2HolderJet a α) (p : FilledCylinder a) :
    filledWeightedEndValue δ (s*C) (s • U) p=s*filledWeightedEndValue δ C U p := by
  simp only [filledWeightedEndValue,filledC2HolderJet_values_smul]
  ring

theorem filledWeightedEndJacobi_add {a : ℝ} {α : ℝ≥0} (δ C D : ℝ)
    (U V : FilledC2HolderJet a α) (p : FilledCylinder a) :
    filledWeightedEndJacobi δ (C+D) (U+V) p=
      filledWeightedEndJacobi δ C U p+filledWeightedEndJacobi δ D V p := by
  simp only [filledWeightedEndJacobi,filledWeightedEndValue_add,filledC2HolderJet_values_add]
  ring

theorem filledWeightedEndJacobi_smul {a : ℝ} {α : ℝ≥0} (δ C s : ℝ)
    (U : FilledC2HolderJet a α) (p : FilledCylinder a) :
    filledWeightedEndJacobi δ (s*C) (s • U) p=s*filledWeightedEndJacobi δ C U p := by
  simp only [filledWeightedEndJacobi,filledWeightedEndValue_smul,filledC2HolderJet_values_smul]
  ring

theorem filledWeightedEndRobin_add {a : ℝ} {α : ℝ≥0} (c δ C D : ℝ)
    (U V : FilledC2HolderJet a α) (θ : AddCircle (2*Real.pi)) :
    filledWeightedEndRobin c δ (C+D) (U+V) θ=
      filledWeightedEndRobin c δ C U θ+filledWeightedEndRobin c δ D V θ := by
  simp only [filledWeightedEndRobin,filledC2HolderJet_values_add]
  ring

theorem filledWeightedEndRobin_smul {a : ℝ} {α : ℝ≥0} (c δ C s : ℝ)
    (U : FilledC2HolderJet a α) (θ : AddCircle (2*Real.pi)) :
    filledWeightedEndRobin c δ (s*C) (s • U) θ=s*filledWeightedEndRobin c δ C U θ := by
  simp only [filledWeightedEndRobin,filledC2HolderJet_values_smul]
  ring

end Steklov.Realization.Analytic
