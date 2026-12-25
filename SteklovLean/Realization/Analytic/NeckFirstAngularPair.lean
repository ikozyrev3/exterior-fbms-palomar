module

public import SteklovLean.Realization.Analytic.Holder.CircleOrthogonality
public import SteklovLean.Realization.Analytic.NeckClassicalFieldAddition
public import SteklovLean.Realization.Analytic.NeckFirstAngularField

@[expose] public section

/-! # The genuine first sine/cosine pair with arbitrary two-end values -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface

def firstAngularClassicalPair (χ : ForceProfileCutoff) (S ac as bc bs : ℝ) : ClassicalCylinderField :=
  (firstHarmonicClassicalField χ S ac bc false).add (firstHarmonicClassicalField χ S as bs true)

theorem firstAngularClassicalPair_jacobi (χ : ForceProfileCutoff) (S ac as bc bs t : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    classicalCylinderJacobiSlice (firstAngularClassicalPair χ S ac as bc bs) t θ =
      fullCoreSource χ t * realCirclePair (2 * Real.pi) 1 (firstEndCoefficient χ S ac bc)
        (firstEndCoefficient χ S as bs) θ := by
  rw [firstAngularClassicalPair, classicalCylinderJacobiSlice_add,
    firstHarmonicClassicalField_jacobi, firstHarmonicClassicalField_jacobi]
  simp only [realAngularMode, realCirclePair, Bool.false_eq_true, ite_false, ite_true]
  ring_nf

theorem firstAngularClassicalPair_endpoint (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 < S)
    (ac as bc bs : ℝ) (right : Bool) (θ : AddCircle (2 * Real.pi)) :
    (firstAngularClassicalPair χ S ac as bc bs).value (if right then S else -S, θ) =
      realCirclePair (2 * Real.pi) 1 (if right then bc else ac) (if right then bs else as) θ := by
  change (firstHarmonicClassicalField χ S ac bc false).value (if right then S else -S, θ) +
    (firstHarmonicClassicalField χ S as bs true).value (if right then S else -S, θ) = _
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [firstHarmonicClassicalField_left χ hS, firstHarmonicClassicalField_left χ hS]
    rfl
  · rw [firstHarmonicClassicalField_right χ hS, firstHarmonicClassicalField_right χ hS]
    rfl

theorem firstAngularClassicalPair_waist (χ : ForceProfileCutoff) (S ac as bc bs : ℝ)
    (θ : AddCircle (2 * Real.pi)) : (firstAngularClassicalPair χ S ac as bc bs).value (0, θ) = 0 := by
  change (firstHarmonicClassicalField χ S ac bc false).value (0, θ) +
    (firstHarmonicClassicalField χ S as bs true).value (0, θ) = 0
  rw [firstHarmonicClassicalField_waist, firstHarmonicClassicalField_waist, add_zero]


end Steklov.Realization.Analytic.Neck
