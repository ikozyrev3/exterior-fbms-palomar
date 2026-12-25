module

public import SteklovLean.Realization.Analytic.FilledDerivativeInterpolation
public import SteklovLean.Realization.Analytic.FilledReflectedSources
public import SteklovLean.Realization.Analytic.FilledRobinGauge

@[expose] public section

/-! The actual flat reflected equation and uniform lower-order absorption.
No interior Schauder estimate is assumed or concluded. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledReflectedFlatLaplacianSource {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) :
    Source FilledDoubledCylinder α := filledEvenReflectedSource (U.val 3+U.val 5)

def filledReflectedDriftLowerSource {a : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (c : ℝ) (U : FilledC2HolderJet a α) : Source FilledDoubledCylinder α :=
  filledEvenReflectedSource ((2*c) • U.val 1+(c^2) • U.val 0+
    sourceProduct (filledCylinderPotentialSource a hα1) (U.val 0))


theorem filledReflectedNeumannDrift_equation {a : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (c : ℝ) (U : FilledC2HolderJet a α) :
    filledReflectedFlatLaplacianSource U+filledReflectedDriftLowerSource hα1 c U =
      filledEvenReflectedSource (filledNeumannDriftJacobiSource hα1 c U) := by
  apply source_ext
  intro p
  change (values (U.val 3) (filledCylinderFold a p)+values (U.val 5) (filledCylinderFold a p))+
      ((2*c)*values (U.val 1) (filledCylinderFold a p)+c^2*values (U.val 0) (filledCylinderFold a p)+
        (2*neckPotential (filledCylinderFold a p).1.val)*values (U.val 0) (filledCylinderFold a p)) =
    ((values (U.val 3) (filledCylinderFold a p)+values (U.val 5) (filledCylinderFold a p)+
      (2*neckPotential (filledCylinderFold a p).1.val)*values (U.val 0) (filledCylinderFold a p))+
      (2*c)*values (U.val 1) (filledCylinderFold a p))+c^2*values (U.val 0) (filledCylinderFold a p)
  ring


theorem norm_filledReflectedDriftLowerSource_le_lower {a c : ℝ} {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) (U : FilledC2HolderJet a α) :
    ‖filledReflectedDriftLowerSource hα1 c U‖ ≤ 9*(‖U.val 0‖+‖U.val 1‖+‖U.val 2‖) := by
  have h1 : ‖(2*c) • U.val 1‖ ≤ 2*‖U.val 1‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*c)]
    exact mul_le_mul_of_nonneg_right (by linarith : 2*c ≤ 2) (norm_nonneg _)
  have h0 : ‖(c^2) • U.val 0‖ ≤ ‖U.val 0‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg c)]
    have hs : c^2 ≤ 1 := by nlinarith only [hc,hc1,sq_nonneg (c-1)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (norm_nonneg (U.val 0))
  have hp : ‖sourceProduct (filledCylinderPotentialSource a hα1) (U.val 0)‖ ≤ 8*‖U.val 0‖ :=
    (norm_sourceProduct_le _ _).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_filledCylinderPotentialSource_le a hα1) (by norm_num : (0 : ℝ) ≤ 2))
      (norm_nonneg _)).trans_eq (by ring))
  apply (norm_filledEvenReflectedSource_le _).trans
  exact (norm_add_le _ _).trans (by
    have he := norm_add_le ((2*c) • U.val 1) ((c^2) • U.val 0)
    nlinarith only [he,h1,h0,hp,norm_nonneg (U.val 1),norm_nonneg (U.val 2)])

theorem filledReflectedDriftLowerSource_absorption {α : ℝ≥0}
    (hα : (α : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a c A : ℝ}, 0 ≤ c → c ≤ 1 → ∀ U : FilledC2HolderJet a α,
      0 ≤ A → (∀ p, |values (U.val 0) p| ≤ A) →
      ‖filledReflectedDriftLowerSource hα.le c U‖ ≤ ε*‖U‖+C*A := by
  obtain ⟨C,hC,hbound⟩ := filledC2_lower_coordinates_absorption hα (show 0 < ε/9 by positivity)
  refine ⟨9*C, by positivity, ?_⟩
  intro a c A hc hc1 U hA hv
  have he := hbound U hA hv
  exact (norm_filledReflectedDriftLowerSource_le_lower hα.le hc hc1 U).trans
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 9)).trans_eq (by ring))

end Steklov.Realization.Analytic
