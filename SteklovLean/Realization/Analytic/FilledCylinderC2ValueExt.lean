module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedUniqueness

@[expose] public section

/-! Compatible closed-cylinder C2 jets are determined by their values.
Consequently equality of physical weighted solutions identifies all jets. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledC2HolderJet_radial_coordinate_eq {a : ℝ} {α : ℝ≥0}
    (U V : FilledC2HolderJet a α) (i : Fin 3)
    (h : U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1=
      V.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) :
    U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2=
      V.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2 := by
  apply source_ext
  intro p
  have hu := (filledC2HolderJet_radial_derivative U i p.1 p.2).derivWithin
    (uniqueDiffOn_Ici a p.1.val p.1.property)
  have hv := (filledC2HolderJet_radial_derivative V i p.1 p.2).derivWithin
    (uniqueDiffOn_Ici a p.1.val p.1.property)
  rw [h] at hu
  exact hu.symm.trans hv

theorem filledC2HolderJet_angular_coordinate_eq {a : ℝ} {α : ℝ≥0}
    (U V : FilledC2HolderJet a α) (i : Fin 3)
    (h : U.val (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1=
      V.val (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1) :
    U.val (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2=
      V.val (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2 := by
  apply source_ext
  intro p
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective p.2
  have hu := (filledC2HolderJet_angular_derivative U i p.1 x).deriv
  have hv := (filledC2HolderJet_angular_derivative V i p.1 x).deriv
  rw [h] at hu
  simpa only [hx] using! hu.symm.trans hv

theorem filledC2HolderJet_ext_value {a : ℝ} {α : ℝ≥0}
    (U V : FilledC2HolderJet a α) (h : ∀ p, values (U.val 0) p=values (V.val 0) p) : U=V := by
  have h0 : U.val 0=V.val 0 := source_ext h
  have h1 : U.val 1=V.val 1 := filledC2HolderJet_radial_coordinate_eq U V 0 h0
  have h2 : U.val 2=V.val 2 := filledC2HolderJet_angular_coordinate_eq U V 0 h0
  have h3 : U.val 3=V.val 3 := filledC2HolderJet_radial_coordinate_eq U V 1 h1
  have h4 : U.val 4=V.val 4 := filledC2HolderJet_radial_coordinate_eq U V 2 h2
  have h5 : U.val 5=V.val 5 := filledC2HolderJet_angular_coordinate_eq U V 2 h2
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem filledWeightedEnd_representation_unique_complete {a δ C D : ℝ} {α : ℝ≥0}
    (hδ : 0<δ) (U V : FilledC2HolderJet a α)
    (h : ∀ p, filledWeightedEndValue δ C U p=filledWeightedEndValue δ D V p) :
    C=D ∧ U=V := by
  obtain ⟨hC,hV⟩ := filledWeightedEnd_representation_unique hδ U V h
  exact ⟨hC,filledC2HolderJet_ext_value U V hV⟩

end Steklov.Realization.Analytic
