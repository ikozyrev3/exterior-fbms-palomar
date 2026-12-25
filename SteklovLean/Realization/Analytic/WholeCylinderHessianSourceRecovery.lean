module

public import SteklovLean.Realization.Analytic.WholeCylinderCompatibleMoments
public import SteklovLean.Realization.Analytic.WholeCylinderFlatMixedSource
public import SteklovLean.Realization.Analytic.WholeCylinderFlatUniformNorms
import all SteklovLean.Realization.Analytic.WholeCylinderCompatibleMoments

@[expose] public section

/-! Actual second coordinate Sources of bounded mean-zero whole-cylinder
solutions equal the constructed Poisson Hessians, including their quotients. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_17715a2f_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

section
variable {α : ℝ≥0} (U : Fin 6 → Source GlobalAngularCylinder α)
    (hR : ∀ (i : Fin 3) (θ : AddCircle (2*Real.pi)) (t : ℝ),
      HasDerivAt (fun x => values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) (x,θ))
        (values (U (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)) t)
    (hA : ∀ (i : Fin 3) (t x : ℝ),
      HasDerivAt (fun y : ℝ => values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1)
        (t,(y : AddCircle (2*Real.pi))))
        (values (U (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2) (t,(x : AddCircle (2*Real.pi)))) x)
    (hα : 0 < (α : ℝ)) (hmean : ∀ sine t, globalSourceMomentBounded (U 0) sine 0 t=0)
include hR hA hα hmean

theorem wholeCylinderSource_radial_value_eq_flat (t : ℝ) (φ : AddCircle (2*Real.pi)) :
    values (U 1) (t,φ)=wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) true t φ := by
  have he : (fun x => values (U 0) (x,φ)) =
      (fun x => wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) false x φ) := by
    funext x
    exact congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F φ)
      (wholeCylinderSourceCircle_eq_flat_of_mean_zero U hR hA hα hmean x)
  have hd := hR 0 φ t
  change HasDerivAt (fun x => values (U 0) (x,φ)) (values (U 1) (t,φ)) t at hd
  rw [he] at hd
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ φ
  have hw := L.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_wholeCylinderFlatCircle hα (wholeCylinderSourceLaplacian U) t)
  have hw' : HasDerivAt (fun x => wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) false x φ)
      (wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) true t φ) t := by
    simpa only [L,Function.comp_def] using! hw
  exact hd.unique hw'

theorem wholeCylinderSource_radial_hessian_value_eq (t : ℝ) (φ : AddCircle (2*Real.pi)) :
    values (U 3) (t,φ)=globalSymmetricPoissonDefect (wholeCylinderSourceLaplacian U) t φ := by
  have he : (fun x => values (U 1) (x,φ)) =
      (fun x => wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) true x φ) :=
    funext (fun x => wholeCylinderSource_radial_value_eq_flat U hR hA hα hmean x φ)
  have hd := hR 1 φ t
  change HasDerivAt (fun x => values (U 1) (x,φ)) (values (U 3) (t,φ)) t at hd
  rw [he] at hd
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ φ
  have hw := L.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_wholeCylinderFlatCircleFirst hα (wholeCylinderSourceLaplacian U) t)
  have hw' : HasDerivAt (fun x => wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) true x φ)
      (globalSymmetricPoissonDefect (wholeCylinderSourceLaplacian U) t φ) t := by
    simpa only [L,Function.comp_def] using! hw
  exact hd.unique hw'

theorem wholeCylinderSource_mixed_hessian_value_eq (t : ℝ) (φ : AddCircle (2*Real.pi)) :
    values (U 4) (t,φ)=globalPoissonMixedDefectBochner (wholeCylinderSourceLaplacian U) t φ := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective φ
  have he : (fun y : ℝ => values (U 1) (t,(y : AddCircle (2*Real.pi)))) =
      (fun y : ℝ => wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) true t
        (y : AddCircle (2*Real.pi))) :=
    funext (fun y => wholeCylinderSource_radial_value_eq_flat U hR hA hα hmean t _)
  have hd := hA 1 t x
  change HasDerivAt (fun y : ℝ => values (U 1) (t,(y : AddCircle (2*Real.pi))))
    (values (U 4) (t,(x : AddCircle (2*Real.pi)))) x at hd
  rw [he] at hd
  simpa only [hx] using hd.unique
    (hasDerivAt_angular_wholeCylinderFlatCircleFirst hα (wholeCylinderSourceLaplacian U) t x)

theorem wholeCylinderSource_radial_hessian_source_eq (hα1 : (α : ℝ) < 1) :
    U 3=globalSymmetricPoissonDefectSource hα hα1 (wholeCylinderSourceLaplacian U) := by
  apply source_ext
  intro p
  rw [values_globalSymmetricPoissonDefectSource]
  exact wholeCylinderSource_radial_hessian_value_eq U hR hA hα hmean p.1 p.2

theorem wholeCylinderSource_mixed_hessian_source_eq (hα1 : (α : ℝ) < 1) :
    U 4=wholeCylinderFlatMixedSource hα hα1 (wholeCylinderSourceLaplacian U) := by
  apply source_ext
  intro p
  rw [wholeCylinderFlatMixedSource_values]
  exact wholeCylinderSource_mixed_hessian_value_eq U hR hA hα hmean p.1 p.2

theorem wholeCylinderSource_angular_hessian_source_eq (hα1 : (α : ℝ) < 1) :
    U 5=wholeCylinderSourceLaplacian U-globalSymmetricPoissonDefectSource hα hα1 (wholeCylinderSourceLaplacian U) := by
  rw [← wholeCylinderSource_radial_hessian_source_eq U hR hA hα hmean hα1]
  change U 5=U 3+U 5-U 3
  abel

theorem wholeCylinderSource_hessian_norm_bounds (hα1 : (α : ℝ) < 1) :
    ‖U 3‖ ≤ max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*‖wholeCylinderSourceLaplacian U‖ ∧
    ‖U 4‖ ≤ max (globalPoissonDefectBound α) (wholeCylinderMixedJointHolderConstant α)*‖wholeCylinderSourceLaplacian U‖ ∧
    ‖U 5‖ ≤ (1+max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α))*‖wholeCylinderSourceLaplacian U‖ := by
  rw [wholeCylinderSource_radial_hessian_source_eq U hR hA hα hmean hα1,
    wholeCylinderSource_mixed_hessian_source_eq U hR hA hα hmean hα1,
    wholeCylinderSource_angular_hessian_source_eq U hR hA hα hmean hα1]
  have hr := norm_globalSymmetricPoissonDefectSource_le hα hα1 (wholeCylinderSourceLaplacian U)
  have hm := norm_wholeCylinderFlatMixedSource_le hα hα1 (wholeCylinderSourceLaplacian U)
  exact ⟨hr,hm,(norm_sub_le _ _).trans ((add_le_add le_rfl hr).trans_eq (by ring))⟩


theorem wholeCylinderSource_angular_value_eq_flat (t : ℝ) (φ : AddCircle (2*Real.pi)) :
    values (U 2) (t,φ)=wholeCylinderFlatAngularCircle hα (wholeCylinderSourceLaplacian U)
      (wholeCylinderSourceLaplacian_mean_zero U hR hA hmean false) t φ := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective φ
  have he : (fun y : ℝ => values (U 0) (t,(y : AddCircle (2*Real.pi)))) =
      (fun y : ℝ => wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) false t
        (y : AddCircle (2*Real.pi))) := by
    funext y
    exact congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F (y : AddCircle (2*Real.pi)))
      (wholeCylinderSourceCircle_eq_flat_of_mean_zero U hR hA hα hmean t)
  have hd := hA 0 t x
  change HasDerivAt (fun y : ℝ => values (U 0) (t,(y : AddCircle (2*Real.pi))))
    (values (U 2) (t,(x : AddCircle (2*Real.pi)))) x at hd
  rw [he] at hd
  simpa only [hx] using hd.unique (hasDerivAt_angular_wholeCylinderFlatCircle hα
    (wholeCylinderSourceLaplacian U) (wholeCylinderSourceLaplacian_mean_zero U hR hA hmean false) t x)

theorem wholeCylinderSource_lower_value_bounds (t : ℝ) (φ : AddCircle (2*Real.pi)) :
    |values (U 0) (t,φ)| ≤ wholeCylinderFlatCircleNormConstant α false*‖wholeCylinderSourceLaplacian U‖ ∧
    |values (U 1) (t,φ)| ≤ wholeCylinderFlatCircleNormConstant α true*‖wholeCylinderSourceLaplacian U‖ ∧
    |values (U 2) (t,φ)| ≤ wholeCylinderFlatAngularNormConstant α*‖wholeCylinderSourceLaplacian U‖ := by
  have hv : values (U 0) (t,φ)=wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) false t φ :=
    congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F φ)
      (wholeCylinderSourceCircle_eq_flat_of_mean_zero U hR hA hα hmean t)
  rw [hv,wholeCylinderSource_radial_value_eq_flat U hR hA hα hmean,
    wholeCylinderSource_angular_value_eq_flat U hR hA hα hmean]
  refine ⟨?_,?_,?_⟩
  · exact ((wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) false t).norm_coe_le_norm φ).trans
      (norm_wholeCylinderFlatCircle_le hα _ false t)
  · exact ((wholeCylinderFlatCircle (wholeCylinderSourceLaplacian U) true t).norm_coe_le_norm φ).trans
      (norm_wholeCylinderFlatCircle_le hα _ true t)
  · exact ((wholeCylinderFlatAngularCircle hα (wholeCylinderSourceLaplacian U)
      (wholeCylinderSourceLaplacian_mean_zero U hR hA hmean false) t).norm_coe_le_norm φ).trans
      (norm_wholeCylinderFlatAngularCircle_le hα _ _ t)

end
end Steklov.Realization.Analytic
