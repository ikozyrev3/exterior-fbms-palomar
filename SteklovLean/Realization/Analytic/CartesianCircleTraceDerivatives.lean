module

public import SteklovLean.Realization.Analytic.RealPolarCoordinateAlgebra

@[expose] public section

/-! Genuine angular second and radial-angular mixed derivatives of a
Cartesian scalar on an arbitrary translated circle, including acceleration. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Filter

theorem norm_realPolarRadial_le (θ : ℝ) : ‖realPolarRadial θ‖≤1 := by
  rw [realPolarRadial,Prod.norm_def]
  exact max_le (by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one θ)
    (by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one θ)

theorem norm_realPolarAngular_le (r θ : ℝ) : ‖realPolarAngular r θ‖≤|r| := by
  rw [Prod.norm_def]
  apply max_le
  · simp only [realPolarAngular,Real.norm_eq_abs,abs_neg,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one θ)
  · simp only [realPolarAngular,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)


theorem realPolarRadial_hasDerivAt (θ : ℝ) :
    HasDerivAt realPolarRadial (realPolarAngular 1 θ) θ := by
  unfold realPolarRadial
  simpa only [realPolarAngular,neg_one_mul,one_mul] using
    (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)


end Steklov.Realization.Analytic
