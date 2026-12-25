module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! Actual plane polar vectors and trace/gradient rotation for arbitrary
continuous linear and bilinear forms. No Hessian symmetry is assumed. -/
noncomputable section
namespace Steklov.Realization.Analytic

def realPolarPoint (r θ : ℝ) : ℝ × ℝ := (r*Real.cos θ,r*Real.sin θ)
def realPolarRadial (θ : ℝ) : ℝ × ℝ := (Real.cos θ,Real.sin θ)
def realPolarAngular (r θ : ℝ) : ℝ × ℝ := (-r*Real.sin θ,r*Real.cos θ)

theorem realPlaneLinear_expand (D : (ℝ × ℝ) →L[ℝ] ℝ) (x : ℝ × ℝ) :
    D x=x.1*D (1,0)+x.2*D (0,1) := by
  have hx : x=x.1 • (1,0)+x.2 • (0,1) := by ext <;> simp
  calc
    _ = D (x.1 • (1,0)+x.2 • (0,1)) := congrArg D hx
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

theorem realPlaneBilinear_expand (H : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ × ℝ) :
    H x y=x.1*y.1*H (1,0) (1,0)+x.1*y.2*H (1,0) (0,1)+
      x.2*y.1*H (0,1) (1,0)+x.2*y.2*H (0,1) (0,1) := by
  have hx : x=x.1 • (1,0)+x.2 • (0,1) := by ext <;> simp
  have hy : y=y.1 • (1,0)+y.2 • (0,1) := by ext <;> simp
  calc
    _ = H (x.1 • (1,0)+x.2 • (0,1)) (y.1 • (1,0)+y.2 • (0,1)) := by rw [← hx,← hy]
    _ = _ := by
      simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring

theorem realPolar_bilinear_trace (H : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (r θ : ℝ) :
    r^2*H (realPolarRadial θ) (realPolarRadial θ)+H (realPolarAngular r θ) (realPolarAngular r θ)=
      r^2*(H (1,0) (1,0)+H (0,1) (0,1)) := by
  rw [realPlaneBilinear_expand H (realPolarRadial θ),realPlaneBilinear_expand H (realPolarAngular r θ)]
  dsimp only [realPolarRadial,realPolarAngular]
  linear_combination (r^2*(H (1,0) (1,0)+H (0,1) (0,1)))*(Real.cos_sq_add_sin_sq θ)

theorem realPolar_linear_first_coordinate (D : (ℝ × ℝ) →L[ℝ] ℝ) {r : ℝ} (hr : r≠0) (θ : ℝ) :
    D (1,0)=Real.cos θ*D (realPolarRadial θ)-(Real.sin θ/r)*D (realPolarAngular r θ) := by
  rw [realPlaneLinear_expand D (realPolarRadial θ),realPlaneLinear_expand D (realPolarAngular r θ)]
  dsimp only [realPolarRadial,realPolarAngular]
  field_simp [hr]
  linear_combination -(D (1,0))*(Real.cos_sq_add_sin_sq θ)

end Steklov.Realization.Analytic
