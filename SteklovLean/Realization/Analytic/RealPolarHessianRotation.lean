module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import SteklovLean.Realization.Analytic.RealPolarCoordinateAlgebra

@[expose] public section

/-! Exact conversion of a genuine symmetric bilinear Hessian from the
orthonormal polar frame to the fixed Cartesian frame. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem realPolar_first_axis (x : ℝ) :
    (1,0)=(Real.cos x) • realPolarRadial x+(-Real.sin x) • realPolarAngular 1 x := by
  ext <;> simp only [realPolarRadial,realPolarAngular,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,one_mul,neg_mul,neg_one_mul]
  · nlinarith [Real.cos_sq_add_sin_sq x]
  · ring

theorem realPolar_second_axis (x : ℝ) :
    (0,1)=(Real.sin x) • realPolarRadial x+(Real.cos x) • realPolarAngular 1 x := by
  ext <;> simp only [realPolarRadial,realPolarAngular,Prod.smul_mk,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,one_mul,neg_mul,neg_one_mul]
  · ring
  · nlinarith [Real.cos_sq_add_sin_sq x]

theorem realPolar_hessian_fixed_frame (H : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) →L[ℝ] ℝ) (x : ℝ)
    (hs : H (realPolarAngular 1 x) (realPolarRadial x)=H (realPolarRadial x) (realPolarAngular 1 x)) :
    let A := H (realPolarRadial x) (realPolarRadial x)
    let B := H (realPolarRadial x) (realPolarAngular 1 x)
    let C := H (realPolarAngular 1 x) (realPolarAngular 1 x)
    H (1,0) (1,0)=Real.cos x^2*A-2*Real.cos x*Real.sin x*B+Real.sin x^2*C ∧
    H (1,0) (0,1)=Real.cos x*Real.sin x*A+(Real.cos x^2-Real.sin x^2)*B-Real.cos x*Real.sin x*C ∧
    H (0,1) (0,1)=Real.sin x^2*A+2*Real.cos x*Real.sin x*B+Real.cos x^2*C := by
  dsimp only
  constructor
  · calc
      _ = H ((Real.cos x) • realPolarRadial x+(-Real.sin x) • realPolarAngular 1 x)
          ((Real.cos x) • realPolarRadial x+(-Real.sin x) • realPolarAngular 1 x) := by
        rw [← realPolar_first_axis]
      _ = _ := by
        simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hs]
        ring
  · constructor
    · calc
        _ = H ((Real.cos x) • realPolarRadial x+(-Real.sin x) • realPolarAngular 1 x)
            ((Real.sin x) • realPolarRadial x+(Real.cos x) • realPolarAngular 1 x) := by
          rw [← realPolar_first_axis,← realPolar_second_axis]
        _ = _ := by
          simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hs]
          ring
    · calc
        _ = H ((Real.sin x) • realPolarRadial x+(Real.cos x) • realPolarAngular 1 x)
            ((Real.sin x) • realPolarRadial x+(Real.cos x) • realPolarAngular 1 x) := by
          rw [← realPolar_second_axis]
        _ = _ := by
          simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hs]
          ring

end Steklov.Realization.Analytic
