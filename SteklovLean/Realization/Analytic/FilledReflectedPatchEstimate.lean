module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Analytic.FilledScaledPatchC2Norm
public import SteklovLean.Realization.Analytic.FilledShiftedNeumannJet

@[expose] public section

/-! Transfer actual local derivative estimates through Neumann reflection.
The Holder remainder is explicit and uses the proved reflected jet norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem abs_filledNeumannReflectedCoordinates {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (U : FilledC2HolderJet a α)
    (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (i : Fin 6) (p : FilledDoubledCylinder) :
    |values (filledNeumannReflectedCoordinates hα U hB i) p|=
      |values (U.val i) (filledCylinderFold a p)| := by
  fin_cases i <;> simp only [filledNeumannReflectedCoordinates,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,Matrix.head_cons,Fin.reduceFinMk,
    filledEvenReflectedSource_values,filledOddReflectedSource_values]
  all_goals simp only [filledOddReflectedValue]; split <;> simp only [abs_neg]

def filledShiftedFold (a ℓ : ℝ) (p : FilledCylinder a) : FilledCylinder a :=
  filledCylinderFold a (p.1.val-ℓ,p.2)

theorem abs_filledShiftedNeumannJet_values {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (U : FilledC2HolderJet a α)
    (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (ℓ : ℝ) (i : Fin 6) (p : FilledCylinder a) :
    |values ((filledShiftedNeumannJet hα U hB ℓ).val i) p|=
      |values (U.val i) (filledShiftedFold a ℓ p)| :=
  abs_filledNeumannReflectedCoordinates hα U hB i _

theorem filledShiftedNeumannJet_scaled_patch_bound {a h A J ℓ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (U : FilledC2HolderJet a α)
    (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (D : Set (FilledCylinder a))
    (hh : 0≤h) (hA : 0≤A) (hJ : 0≤J)
    (hv : ∀ p∈D, |values (U.val 0) (filledShiftedFold a ℓ p)|≤A)
    (hf : ∀ (i : Fin 2) p, p∈D →
      h*|values (U.val (⟨i.val+1,by omega⟩ : Fin 6)) (filledShiftedFold a ℓ p)|≤6*A+13*J)
    (hs : ∀ (i : Fin 3) p, p∈D →
      h^2*|values (U.val (⟨i.val+3,by omega⟩ : Fin 6)) (filledShiftedFold a ℓ p)|≤4*A+12*J)
    (hH : h^2*h^(α : ℝ)*(2*‖U‖)≤J) :
    filledScaledPatchC2Norm h D (filledShiftedNeumannJet hα U hB ℓ)≤25*A+65*J := by
  apply filledScaledPatchC2Norm_le _ D hh hA hJ
  · intro p hp
    rw [abs_filledShiftedNeumannJet_values]
    exact hv p hp
  · intro i p hp
    rw [abs_filledShiftedNeumannJet_values]
    exact hf i p hp
  · intro i p hp
    rw [abs_filledShiftedNeumannJet_values]
    exact hs i p hp
  · intro i
    have hq : ‖quotient ((filledShiftedNeumannJet hα U hB ℓ).val i)‖≤2*‖U‖ := by
      have hc : ‖quotient ((filledShiftedNeumannJet hα U hB ℓ).val i)‖≤
          ‖(filledShiftedNeumannJet hα U hB ℓ).val i‖ := by
        rw [norm_source_eq]
        exact le_max_right _ _
      exact hc.trans ((norm_filledC2HolderJet_coordinate_le
        (filledShiftedNeumannJet hα U hB ℓ) i).trans (norm_filledShiftedNeumannJet_le hα U hB ℓ))
    exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans hH


end Steklov.Realization.Analytic
