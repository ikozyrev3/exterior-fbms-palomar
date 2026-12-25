module

public import SteklovLean.Realization.Analytic.RealPolarCoordinateAlgebra
public import SteklovLean.Realization.Analytic.SecondCurveDerivative

@[expose] public section

/-! Actual first and second radial/angular derivatives of a locally C2
scalar, including the acceleration term of angular coordinate curves. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem realPolarPoint_radial_hasDerivAt (r θ : ℝ) :
    HasDerivAt (fun t => realPolarPoint t θ) (realPolarRadial θ) r := by
  simpa only [realPolarPoint,realPolarRadial,one_mul] using!
    ((hasDerivAt_id r).mul_const (Real.cos θ)).prodMk ((hasDerivAt_id r).mul_const (Real.sin θ))

theorem realPolarPoint_angular_hasDerivAt (r θ : ℝ) :
    HasDerivAt (realPolarPoint r) (realPolarAngular r θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).const_mul r).prodMk ((Real.hasDerivAt_sin θ).const_mul r)
  exact h.congr_deriv (by ext <;> simp [realPolarAngular] <;> ring)

theorem realPolarAngular_hasDerivAt (r θ : ℝ) :
    HasDerivAt (realPolarAngular r) (-r*Real.cos θ,-r*Real.sin θ) θ := by
  have h := ((Real.hasDerivAt_sin θ).const_mul (-r)).prodMk ((Real.hasDerivAt_cos θ).const_mul r)
  exact h.congr_deriv (by ext <;> simp <;> ring)

theorem realPolar_radial_hasDerivAt {u : (ℝ × ℝ) → ℝ} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (realPolarPoint r θ)) :
    HasDerivAt (fun t => u (realPolarPoint t θ))
      (fderiv ℝ u (realPolarPoint r θ) (realPolarRadial θ)) r :=
  hu.hasFDerivAt.comp_hasDerivAt r (realPolarPoint_radial_hasDerivAt r θ)

theorem realPolar_angular_hasDerivAt {u : (ℝ × ℝ) → ℝ} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (realPolarPoint r θ)) :
    HasDerivAt (fun β => u (realPolarPoint r β))
      (fderiv ℝ u (realPolarPoint r θ) (realPolarAngular r θ)) θ :=
  hu.hasFDerivAt.comp_hasDerivAt θ (realPolarPoint_angular_hasDerivAt r θ)

theorem realPolar_second_radial_hasDerivAt {u : (ℝ × ℝ) → ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) :
    HasDerivAt (fun s => deriv (fun t => u (realPolarPoint t θ)) s)
      ((fderiv ℝ (fderiv ℝ u) (realPolarPoint r θ) (realPolarRadial θ)) (realPolarRadial θ)) r := by
  have h := hasSecondDerivAt_curve (c := fun t => realPolarPoint t θ)
    (v := fun _ => realPolarRadial θ) (t := r) hu (fun s => realPolarPoint_radial_hasDerivAt s θ)
    (hasDerivAt_const r (realPolarRadial θ))
  simpa only [map_zero,add_zero] using h

theorem realPolar_second_angular_hasDerivAt {u : (ℝ × ℝ) → ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) :
    HasDerivAt (fun φ => deriv (fun β => u (realPolarPoint r β)) φ)
      ((fderiv ℝ (fderiv ℝ u) (realPolarPoint r θ) (realPolarAngular r θ)) (realPolarAngular r θ)+
        fderiv ℝ u (realPolarPoint r θ) (-r*Real.cos θ,-r*Real.sin θ)) θ :=
  hasSecondDerivAt_curve hu (fun β => realPolarPoint_angular_hasDerivAt r β) (realPolarAngular_hasDerivAt r θ)

end Steklov.Realization.Analytic
