module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.FilledCylinderUnitSource
public import SteklovLean.Realization.Analytic.NeckCoordinateC2NormComparison

@[expose] public section

/-! Actual coordinate fields of the complete weighted solution on literal
unit charts, and their component and operator C2,alpha norm bounds. -/
noncomputable section
open scoped NNReal BigOperators
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_d3c05ce6_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledUnitJet {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) (t : Ici a) (θ : ℝ)
    (i : Fin 6) : Source (FilledUnitPatch t.val) α := filledUnitPatchSource t θ (U.val i)

theorem norm_filledUnitJet_le {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (t : Ici a) (θ : ℝ) (i : Fin 6) : ‖filledUnitJet U t θ i‖≤‖U‖ :=
  (norm_nonexpandingSourcePullback_le (filledUnitPatchContinuous t θ)
    (isometry_filledUnitPatchMap t θ).lipschitzWith (U.val i)).trans
      (norm_filledC2HolderJet_coordinate_le U i)


theorem filledUnitJet_component_size_le {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (t : Ici a) (θ : ℝ) : coordinateComponentC2Size 1 (filledUnitJet U t θ)≤9*‖U‖ := by
  have hv (i : Fin 6) : ‖values (filledUnitJet U t θ i)‖≤‖U‖ :=
    (norm_fst_le (filledUnitJet U t θ i).val).trans (norm_filledUnitJet_le U t θ i)
  have hh (i : Fin 3) : ‖quotient (filledUnitJet U t θ (neckSecondCoordinateIndex i))‖≤‖U‖ :=
    (norm_snd_le (filledUnitJet U t θ (neckSecondCoordinateIndex i)).val).trans
      (norm_filledUnitJet_le U t θ _)
  unfold coordinateComponentC2Size
  simp only [one_pow,Real.one_rpow,one_mul]
  exact (add_le_add (Finset.sum_le_sum (fun i _ => hv i))
    (Finset.sum_le_sum (fun i _ => hh i))).trans_eq (by simp; ring)

def filledUnitC2Size {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) (t : Ici a) (θ : ℝ) : ℝ :=
  coordinateTensorC2Size 1 (filledUnitJet U t θ)

theorem filledUnitC2Size_le {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (t : Ici a) (θ : ℝ) : filledUnitC2Size U t θ≤18*‖U‖ :=
  (coordinateTensorC2Size_le_twice_components (by norm_num : (0 : ℝ)<1) _).trans
    ((mul_le_mul_of_nonneg_left (filledUnitJet_component_size_le U t θ) (by norm_num)).trans_eq (by ring))

theorem filledUnitC2Size_nonneg {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (t : Ici a) (θ : ℝ) : 0≤filledUnitC2Size U t θ := by
  unfold filledUnitC2Size coordinateTensorC2Size
  positivity

end Steklov.Realization.Analytic
