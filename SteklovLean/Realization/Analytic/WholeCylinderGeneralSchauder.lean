module

public import SteklovLean.Realization.Analytic.Holder.OneSidedDerivativeInterpolation
public import SteklovLean.Realization.Analytic.WholeCylinderMeanDecomposition
import all SteklovLean.Realization.Analytic.WholeCylinderMeanDecomposition

@[expose] public section

/-! The global whole-cylinder a priori Schauder estimate for arbitrary
bounded compatible jets. The actual angular zero mode is estimated,
not discarded or assumed zero. Local Schauder estimates remain separate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_e393ccfa_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem wholeCylinderMeanProjection_value_bound {α : ℝ≥0} {A : ℝ}
    (q : Source GlobalAngularCylinder α) (hv : ∀ p, |values q p| ≤ A) (p : GlobalAngularCylinder) :
    |values (wholeCylinderMeanProjectionCLM α q) p| ≤ A := by
  change |angularMoment (2*Real.pi) (fun θ => values q (p.1,θ)) false 0| ≤ A
  simp only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,
    fourier_zero,Complex.one_re,one_mul]
  have he := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (f := fun θ => values q (p.1,θ)) (C := A)
    (Filter.Eventually.of_forall (fun θ => hv (p.1,θ)))
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using he

section
variable {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α)
    (hR : ∀ (i : Fin 3) (θ : AddCircle (2*Real.pi)) (t : ℝ),
      HasDerivAt (fun x => values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) (x,θ))
        (values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)) t)
    (hA : ∀ (i : Fin 3) (t x : ℝ),
      HasDerivAt (fun y : ℝ => values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1)
        (t,(y : AddCircle (2*Real.pi))))
        (values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2) (t,(x : AddCircle (2*Real.pi)))) x)
include hA

theorem wholeCylinderMeanCoordinates_angular_target_zero (i : Fin 3) :
    wholeCylinderMeanCoordinates U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2=0 :=
  wholeCylinderMeanProjection_of_angular_derivative _ _ (hA i)

theorem wholeCylinderMeanCoordinates_radial_hessian_eq :
    wholeCylinderMeanCoordinates U 3=wholeCylinderMeanProjectionCLM α (wholeCylinderSourceLaplacian U) := by
  have hz : wholeCylinderMeanProjectionCLM α (U 5)=0 :=
    wholeCylinderMeanCoordinates_angular_target_zero U hA 2
  change wholeCylinderMeanProjectionCLM α (U 3)=wholeCylinderMeanProjectionCLM α (U 3+U 5)
  rw [map_add,hz,add_zero]

include hR

theorem wholeCylinderMeanCoordinates_first_value_bound {A : ℝ}
    (hv : ∀ p, |values (U 0) p| ≤ A) (p : GlobalAngularCylinder) :
    |values (wholeCylinderMeanCoordinates U 1) p| ≤ 2*A+‖wholeCylinderSourceLaplacian U‖ := by
  have h0 (x : ℝ) : |values (wholeCylinderMeanCoordinates U 0) (x,p.2)| ≤ A :=
    wholeCylinderMeanProjection_value_bound (U 0) hv (x,p.2)
  have h2 (x : ℝ) : |values (wholeCylinderMeanCoordinates U 3) (x,p.2)| ≤ ‖wholeCylinderSourceLaplacian U‖ := by
    rw [wholeCylinderMeanCoordinates_radial_hessian_eq U hA]
    exact (abs_values_le_norm _ _).trans (norm_wholeCylinderMeanProjectionCLM_apply_le _)
  have he := abs_derivative_le_of_halfLine_bounds (a := p.1) (t := p.1) (h := 1) le_rfl
    (by norm_num) (norm_nonneg (wholeCylinderSourceLaplacian U))
    (fun x _ => (wholeCylinderMeanCoordinates_radial U hR 0 p.2 x).hasDerivWithinAt)
    (fun x _ => (wholeCylinderMeanCoordinates_radial U hR 1 p.2 x).hasDerivWithinAt)
    (fun x _ => h0 x) (fun x _ => h2 x)
  simpa only [div_one,mul_one,Prod.eta,filledC2EdgeIndices] using! he

theorem wholeCylinderMeanCoordinates_norm_bound {A : ℝ} (hα1 : (α : ℝ) ≤ 1) (hA0 : 0 ≤ A)
    (hv : ∀ p, |values (U 0) p| ≤ A) :
    ‖wholeCylinderMeanCoordinates U‖ ≤ 4*A+2*‖wholeCylinderSourceLaplacian U‖ := by
  have hQ := norm_nonneg (wholeCylinderSourceLaplacian U)
  have hn3 : ‖wholeCylinderMeanCoordinates U 3‖ ≤ ‖wholeCylinderSourceLaplacian U‖ := by
    rw [wholeCylinderMeanCoordinates_radial_hessian_eq U hA]
    exact norm_wholeCylinderMeanProjectionCLM_apply_le _
  have hz2 : wholeCylinderMeanCoordinates U 2=0 := wholeCylinderMeanCoordinates_angular_target_zero U hA 0
  have hz4 : wholeCylinderMeanCoordinates U 4=0 := wholeCylinderMeanCoordinates_angular_target_zero U hA 1
  have hz5 : wholeCylinderMeanCoordinates U 5=0 := wholeCylinderMeanCoordinates_angular_target_zero U hA 2
  have hb (j : Fin 6) (p : GlobalAngularCylinder) :
      |values (wholeCylinderMeanCoordinates U j) p| ≤ 2*A+‖wholeCylinderSourceLaplacian U‖ := by
    fin_cases j
    · exact (wholeCylinderMeanProjection_value_bound (U 0) hv p).trans (by linarith)
    · exact wholeCylinderMeanCoordinates_first_value_bound U hR hA hv p
    · change |values (wholeCylinderMeanCoordinates U 2) p| ≤ _
      rw [hz2]; change |(0 : ℝ)| ≤ _; simp only [abs_zero]; positivity
    · exact (abs_values_le_norm _ _).trans (hn3.trans (by linarith))
    · change |values (wholeCylinderMeanCoordinates U 4) p| ≤ _
      rw [hz4]; change |(0 : ℝ)| ≤ _; simp only [abs_zero]; positivity
    · change |values (wholeCylinderMeanCoordinates U 5) p| ≤ _
      rw [hz5]; change |(0 : ℝ)| ≤ _; simp only [abs_zero]; positivity
  have hl (i : Fin 3) : ‖wholeCylinderMeanCoordinates U i.castSucc.castSucc.castSucc‖ ≤
      4*A+2*‖wholeCylinderSourceLaplacian U‖ :=
    (norm_wholeCylinder_lower_coordinate_le_of_bounds (wholeCylinderMeanCoordinates U)
      (wholeCylinderMeanCoordinates_radial U hR) (wholeCylinderMeanCoordinates_angular U hA)
      (by positivity : 0 ≤ 2*A+‖wholeCylinderSourceLaplacian U‖) hα1 i hb).trans_eq (by ring)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hn3.trans (by linarith)
  · change ‖wholeCylinderMeanCoordinates U 4‖ ≤ _
    rw [hz4,norm_zero]; positivity
  · change ‖wholeCylinderMeanCoordinates U 5‖ ≤ _
    rw [hz5,norm_zero]; positivity

theorem wholeCylinder_general_schauder_norm_bound {A : ℝ}
    (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hA0 : 0 ≤ A)
    (hv : ∀ p, |values (U 0) p| ≤ A) :
    ‖U‖ ≤ (2+4*wholeCylinderMeanZeroValueConstant α)*‖wholeCylinderSourceLaplacian U‖+4*A := by
  have h0 := wholeCylinderMeanCoordinates_norm_bound U hR hA hα1.le hA0 hv
  have h1 := wholeCylinder_nonzero_part_schauder_bound U hR hA hα hα1
  calc
    ‖U‖ = ‖wholeCylinderMeanCoordinates U+wholeCylinderMeanZeroCoordinates U‖ :=
      congrArg norm (wholeCylinderMean_decomposition U)
    _ ≤ ‖wholeCylinderMeanCoordinates U‖+‖wholeCylinderMeanZeroCoordinates U‖ := norm_add_le _ _
    _ ≤ (4*A+2*‖wholeCylinderSourceLaplacian U‖)+
        (4*wholeCylinderMeanZeroValueConstant α)*‖wholeCylinderSourceLaplacian U‖ := add_le_add h0 h1
    _ = _ := by ring

end
end Steklov.Realization.Analytic
