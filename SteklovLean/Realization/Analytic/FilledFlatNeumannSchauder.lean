module

public import SteklovLean.Realization.Analytic.FilledReflectedDerivativeCompatibility
public import SteklovLean.Realization.Analytic.FilledReflectedFlatMoments
public import SteklovLean.Realization.Analytic.WholeCylinderGeneralSchauder
import all SteklovLean.Realization.Analytic.FilledReflectedDerivativeCompatibility
import all SteklovLean.Realization.Analytic.WholeCylinderGeneralSchauder

@[expose] public section

/-! Genuine global flat Neumann Schauder bound on every closed half-cylinder,
with a constant independent of its endpoint. The local Robin estimate is
not assumed here. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem filledFlatNeumann_schauder_norm_bound {a A : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (U : FilledC2HolderJet a α)
    (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (hA0 : 0 ≤ A)
    (hv : ∀ p, |values (U.val 0) p| ≤ A) :
    ‖U‖ ≤ (2+4*wholeCylinderMeanZeroValueConstant α)*‖U.val 3+U.val 5‖+4*A := by
  have hraw (p : FilledDoubledCylinder) :
      |values (filledNeumannReflectedCoordinates hα U hB 0) p| ≤ A := by
    exact hv (filledCylinderFold a p)
  have he := wholeCylinder_general_schauder_norm_bound (filledNeumannReflectedCoordinates hα U hB)
    (filledNeumannReflectedCoordinates_radial_derivative hα U hB)
    (filledNeumannReflectedCoordinates_angular_derivative hα U hB) hα hα1 hA0 hraw
  rw [filledReflectedCoordinates_laplacian_identity hα U hB] at he
  have hn : ‖filledReflectedFlatLaplacianSource U‖ ≤ ‖U.val 3+U.val 5‖ :=
    norm_filledEvenReflectedSource_le _
  have hC : 0 ≤ 2+4*wholeCylinderMeanZeroValueConstant α := by
    have hK := (wholeCylinderMeanZeroValueConstant_bounds α).1
    positivity
  exact (norm_filledNeumannReflectedCoordinates_lower hα U hB).trans
    (he.trans (add_le_add (mul_le_mul_of_nonneg_left hn hC) le_rfl))

end Steklov.Realization.Analytic
