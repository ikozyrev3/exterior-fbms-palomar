module

public import SteklovLean.Realization.Analytic.RealPolarDerivatives

@[expose] public section

/-! Actual Euclidean Hessian frame readings include polar connection
terms; they are derived from genuine Frechet chain rules. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem realPolar_hessian_radial_identity {u : (ℝ×ℝ)→ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) :
    fderiv ℝ (fderiv ℝ u) (realPolarPoint r θ) (realPolarRadial θ) (realPolarRadial θ)=
      deriv (fun s => deriv (fun t => u (realPolarPoint t θ)) s) r :=
  (realPolar_second_radial_hasDerivAt hu).deriv.symm

theorem realPolar_hessian_tangent_identity {u : (ℝ×ℝ)→ℝ} {r θ : ℝ} (hr : r≠0)
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) :
    fderiv ℝ (fderiv ℝ u) (realPolarPoint r θ) (realPolarAngular 1 θ) (realPolarAngular 1 θ)=
      deriv (fun x => deriv (fun y => u (realPolarPoint r y)) x) θ/r^2+
        deriv (fun t => u (realPolarPoint t θ)) r/r := by
  let H := fderiv ℝ (fderiv ℝ u) (realPolarPoint r θ)
  let D := fderiv ℝ u (realPolarPoint r θ)
  have ha : realPolarAngular r θ=r • realPolarAngular 1 θ := by
    ext <;> simp only [realPolarAngular,Prod.smul_mk,smul_eq_mul,neg_mul,one_mul] <;> ring
  have hc : (-r*Real.cos θ,-r*Real.sin θ)=(-r) • realPolarRadial θ := rfl
  rw [(realPolar_second_angular_hasDerivAt hu).deriv,
    (realPolar_radial_hasDerivAt (hu.differentiableAt (by norm_num))).deriv]
  change H (realPolarAngular 1 θ) (realPolarAngular 1 θ)=
    (H (realPolarAngular r θ) (realPolarAngular r θ)+D (-r*Real.cos θ,-r*Real.sin θ))/r^2+
      D (realPolarRadial θ)/r
  simp only [ha,hc,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp
  <;> ring

end Steklov.Realization.Analytic
