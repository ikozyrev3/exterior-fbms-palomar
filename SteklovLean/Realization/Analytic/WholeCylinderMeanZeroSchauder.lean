module

public import SteklovLean.Realization.Analytic.WholeCylinderHessianSourceRecovery
public import SteklovLean.Realization.Analytic.WholeCylinderLowerHolderBounds
import all SteklovLean.Realization.Analytic.WholeCylinderHessianSourceRecovery
import all SteklovLean.Realization.Analytic.WholeCylinderLowerHolderBounds

@[expose] public section

/-! A proved global whole-cylinder Schauder estimate in the mean-zero sector.
All coordinate Holder norms are controlled by the actual flat Laplacian.
The general zeroth mode and local estimates remain separate obligations. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def wholeCylinderMeanZeroValueConstant (α : ℝ≥0) : ℝ :=
  wholeCylinderFlatCircleNormConstant α false+wholeCylinderFlatCircleNormConstant α true+
    wholeCylinderFlatAngularNormConstant α+1+
    2*max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+
    max (globalPoissonDefectBound α) (wholeCylinderMixedJointHolderConstant α)

theorem wholeCylinderMeanZeroValueConstant_bounds (α : ℝ≥0) :
    0 ≤ wholeCylinderMeanZeroValueConstant α ∧
    wholeCylinderFlatCircleNormConstant α false ≤ wholeCylinderMeanZeroValueConstant α ∧
    wholeCylinderFlatCircleNormConstant α true ≤ wholeCylinderMeanZeroValueConstant α ∧
    wholeCylinderFlatAngularNormConstant α ≤ wholeCylinderMeanZeroValueConstant α ∧
    max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α) ≤ wholeCylinderMeanZeroValueConstant α ∧
    max (globalPoissonDefectBound α) (wholeCylinderMixedJointHolderConstant α) ≤ wholeCylinderMeanZeroValueConstant α ∧
    1+max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α) ≤ wholeCylinderMeanZeroValueConstant α := by
  have h0 := wholeCylinderFlatCircleNormConstant_nonneg α false
  have h1 := wholeCylinderFlatCircleNormConstant_nonneg α true
  have hB := globalPoissonDefectBound_nonneg α
  have hA : 0 ≤ wholeCylinderFlatAngularNormConstant α := by
    unfold wholeCylinderFlatAngularNormConstant
    positivity
  have hR : 0 ≤ max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α) :=
    hB.trans (le_max_left _ _)
  have hM : 0 ≤ max (globalPoissonDefectBound α) (wholeCylinderMixedJointHolderConstant α) :=
    hB.trans (le_max_left _ _)
  unfold wholeCylinderMeanZeroValueConstant
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

section
variable {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α)
    (hR : ∀ (i : Fin 3) (θ : AddCircle (2*Real.pi)) (t : ℝ),
      HasDerivAt (fun x => values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) (x,θ))
        (values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)) t)
    (hA : ∀ (i : Fin 3) (t x : ℝ),
      HasDerivAt (fun y : ℝ => values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1)
        (t,(y : AddCircle (2*Real.pi))))
        (values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2) (t,(x : AddCircle (2*Real.pi)))) x)
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hmean : ∀ sine t, globalSourceMomentBounded (U 0) sine 0 t=0)
include hR hA hα hα1 hmean

theorem wholeCylinderMeanZero_coordinate_value_bound (i : Fin 6) (p : GlobalAngularCylinder) :
    |values (U i) p| ≤ wholeCylinderMeanZeroValueConstant α*‖wholeCylinderSourceLaplacian U‖ := by
  have hK := wholeCylinderMeanZeroValueConstant_bounds α
  have hl := wholeCylinderSource_lower_value_bounds U hR hA hα hmean p.1 p.2
  have hh := wholeCylinderSource_hessian_norm_bounds U hR hA hα hmean hα1
  have hm (c : ℝ) (hc : c ≤ wholeCylinderMeanZeroValueConstant α) :
      c*‖wholeCylinderSourceLaplacian U‖ ≤ wholeCylinderMeanZeroValueConstant α*‖wholeCylinderSourceLaplacian U‖ :=
    mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  fin_cases i
  · exact hl.1.trans (hm _ hK.2.1)
  · exact hl.2.1.trans (hm _ hK.2.2.1)
  · exact hl.2.2.trans (hm _ hK.2.2.2.1)
  · exact (abs_values_le_norm _ _).trans (hh.1.trans (hm _ hK.2.2.2.2.1))
  · exact (abs_values_le_norm _ _).trans (hh.2.1.trans (hm _ hK.2.2.2.2.2.1))
  · exact (abs_values_le_norm _ _).trans (hh.2.2.trans (hm _ hK.2.2.2.2.2.2))

theorem wholeCylinderMeanZero_schauder_norm_bound :
    ‖U‖ ≤ (2*wholeCylinderMeanZeroValueConstant α)*‖wholeCylinderSourceLaplacian U‖ := by
  have hK := wholeCylinderMeanZeroValueConstant_bounds α
  have hQ := norm_nonneg (wholeCylinderSourceLaplacian U)
  have hb := wholeCylinderMeanZero_coordinate_value_bound U hR hA hα hα1 hmean
  have hl (i : Fin 3) : ‖U i.castSucc.castSucc.castSucc‖ ≤
      (2*wholeCylinderMeanZeroValueConstant α)*‖wholeCylinderSourceLaplacian U‖ :=
    (norm_wholeCylinder_lower_coordinate_le_of_bounds U hR hA (mul_nonneg hK.1 hQ)
      hα1.le i hb).trans_eq (by ring)
  have hh := wholeCylinderSource_hessian_norm_bounds U hR hA hα hmean hα1
  have hm (c : ℝ) (hc : c ≤ wholeCylinderMeanZeroValueConstant α) :
      c*‖wholeCylinderSourceLaplacian U‖ ≤ (2*wholeCylinderMeanZeroValueConstant α)*‖wholeCylinderSourceLaplacian U‖ := by
    have he := mul_le_mul_of_nonneg_right hc hQ
    nlinarith only [he,mul_nonneg hK.1 hQ]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK.1) hQ)).mpr
  intro i
  fin_cases i
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hh.1.trans (hm _ hK.2.2.2.2.1)
  · exact hh.2.1.trans (hm _ hK.2.2.2.2.2.1)
  · exact hh.2.2.trans (hm _ hK.2.2.2.2.2.2)

end
end Steklov.Realization.Analytic
