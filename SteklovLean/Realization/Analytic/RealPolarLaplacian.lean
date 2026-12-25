module

public import SteklovLean.Realization.Analytic.RealPolarDerivatives
public import SteklovLean.Realization.Analytic.SecondDirectionalLineDerivative

@[expose] public section

/-! Actual Cartesian/polar Laplacian and first-coordinate drift identities
for locally C2 scalars away from the polar origin. -/
noncomputable section
namespace Steklov.Realization.Analytic

def realCartesianLaplacian (u : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => u (t,z.2)) s) z.1+
    deriv (fun φ => deriv (fun θ => u (z.1,θ)) φ) z.2

theorem realCartesianLaplacian_eq_polar {u : (ℝ × ℝ) → ℝ} {r θ : ℝ} (hr : r≠0)
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) :
    realCartesianLaplacian u (realPolarPoint r θ)=
      deriv (fun s => deriv (fun t => u (realPolarPoint t θ)) s) r+
      deriv (fun t => u (realPolarPoint t θ)) r/r+
      deriv (fun φ => deriv (fun β => u (realPolarPoint r β)) φ) θ/r^2 := by
  let z := realPolarPoint r θ
  let D := fderiv ℝ u z
  let H := fderiv ℝ (fderiv ℝ u) z
  have hx := second_fderiv_eq_radial_deriv z hu
  have hy := second_fderiv_eq_angular_deriv z hu
  rw [second_fderiv_apply_const hu (1,0) (1,0)] at hx
  rw [second_fderiv_apply_const hu (0,1) (0,1)] at hy
  have hacc : D (-r*Real.cos θ,-r*Real.sin θ)=(-r)*D (realPolarRadial θ) := by
    have he : (-r*Real.cos θ,-r*Real.sin θ)=(-r) • realPolarRadial θ := rfl
    rw [he,map_smul,smul_eq_mul]
  unfold realCartesianLaplacian
  rw [← hx,← hy,(realPolar_second_radial_hasDerivAt hu).deriv,
    (realPolar_radial_hasDerivAt (hu.differentiableAt (by norm_num))).deriv,
    (realPolar_second_angular_hasDerivAt hu).deriv]
  change H (1,0) (1,0)+H (0,1) (0,1)=
    H (realPolarRadial θ) (realPolarRadial θ)+D (realPolarRadial θ)/r+
    (H (realPolarAngular r θ) (realPolarAngular r θ)+D (-r*Real.cos θ,-r*Real.sin θ))/r^2
  rw [hacc]
  have ht := realPolar_bilinear_trace H r θ
  field_simp [hr]
  linear_combination -ht

theorem realCartesian_first_eq_polar {u : (ℝ × ℝ) → ℝ} {r θ : ℝ} (hr : r≠0)
    (hu : DifferentiableAt ℝ u (realPolarPoint r θ)) :
    deriv (fun x => u (x,(realPolarPoint r θ).2)) (realPolarPoint r θ).1=
      Real.cos θ*deriv (fun t => u (realPolarPoint t θ)) r-
      (Real.sin θ/r)*deriv (fun φ => u (realPolarPoint r φ)) θ := by
  have hline : HasDerivAt (fun x : ℝ => (x,(realPolarPoint r θ).2)) (1,0) (realPolarPoint r θ).1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hx : HasDerivAt (fun x => u (x,(realPolarPoint r θ).2))
      (fderiv ℝ u (realPolarPoint r θ) (1,0)) (realPolarPoint r θ).1 :=
    hu.hasFDerivAt.comp_hasDerivAt (realPolarPoint r θ).1 hline
  rw [hx.deriv,(realPolar_radial_hasDerivAt hu).deriv,(realPolar_angular_hasDerivAt hu).deriv]
  exact realPolar_linear_first_coordinate _ hr θ

theorem realCartesian_drift_potential_eq_polar {u : (ℝ × ℝ) → ℝ} {r θ : ℝ} (hr : r≠0)
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) (b V : ℝ) :
    realCartesianLaplacian u (realPolarPoint r θ)+
      b*deriv (fun x => u (x,(realPolarPoint r θ).2)) (realPolarPoint r θ).1+V*u (realPolarPoint r θ)=
      deriv (fun s => deriv (fun t => u (realPolarPoint t θ)) s) r+
      deriv (fun t => u (realPolarPoint t θ)) r/r+
      deriv (fun φ => deriv (fun β => u (realPolarPoint r β)) φ) θ/r^2+
      (b*Real.cos θ)*deriv (fun t => u (realPolarPoint t θ)) r+
      (-b*Real.sin θ)/r*deriv (fun φ => u (realPolarPoint r φ)) θ+V*u (realPolarPoint r θ) := by
  rw [realCartesianLaplacian_eq_polar hr hu,realCartesian_first_eq_polar hr (hu.differentiableAt (by norm_num))]
  ring

end Steklov.Realization.Analytic
