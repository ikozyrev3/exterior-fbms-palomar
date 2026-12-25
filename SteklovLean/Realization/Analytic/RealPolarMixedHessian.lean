module

public import SteklovLean.Realization.Analytic.RealPolarDerivatives

@[expose] public section

/-! Actual mixed Euclidean Hessian reading with the polar connection term,
proved by differentiation of the genuine angular derivative along radius. -/
noncomputable section
namespace Steklov.Realization.Analytic

theorem realPolarAngular_radial_hasDerivAt (r θ : ℝ) :
    HasDerivAt (fun s => realPolarAngular s θ) (realPolarAngular 1 θ) r := by
  unfold realPolarAngular
  simpa only [neg_one_mul,one_mul,Pi.neg_apply,id_eq] using
    (((hasDerivAt_id r).neg.mul_const (Real.sin θ)).prodMk
      ((hasDerivAt_id r).mul_const (Real.cos θ)))

theorem realPolar_differentialAngular_radial_hasDerivAt {u : (ℝ×ℝ)→ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) :
    HasDerivAt (fun s => fderiv ℝ u (realPolarPoint s θ) (realPolarAngular s θ))
      (fderiv ℝ (fderiv ℝ u) (realPolarPoint r θ) (realPolarRadial θ) (realPolarAngular r θ)+
        fderiv ℝ u (realPolarPoint r θ) (realPolarAngular 1 θ)) r := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) (realPolarPoint r θ) :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1≤2)).differentiableAt (by norm_num)
  have hg : HasDerivAt (fun s => fderiv ℝ u (realPolarPoint s θ))
      (fderiv ℝ (fderiv ℝ u) (realPolarPoint r θ) (realPolarRadial θ)) r :=
    hdf.hasFDerivAt.comp_hasDerivAt r (realPolarPoint_radial_hasDerivAt r θ)
  have hv := realPolarAngular_radial_hasDerivAt r θ
  exact hg.clm_apply hv

theorem realPolar_angular_derivative_eventually_eq_radial {u : (ℝ×ℝ)→ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) :
    (fun s => deriv (fun y => u (realPolarPoint s y)) θ)=ᶠ[nhds r]
      (fun s => fderiv ℝ u (realPolarPoint s θ) (realPolarAngular s θ)) := by
  have hnear := (realPolarPoint_radial_hasDerivAt r θ).continuousAt.eventually (hu.eventually (by norm_num))
  filter_upwards [hnear] with s hs
  exact (realPolar_angular_hasDerivAt (r := s) (θ := θ) (hs.differentiableAt (by norm_num))).deriv

theorem realPolar_mixed_radial_hasDerivAt {u : (ℝ×ℝ)→ℝ} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) :
    HasDerivAt (fun s => deriv (fun y => u (realPolarPoint s y)) θ)
      (fderiv ℝ (fderiv ℝ u) (realPolarPoint r θ) (realPolarRadial θ) (realPolarAngular r θ)+
        fderiv ℝ u (realPolarPoint r θ) (realPolarAngular 1 θ)) r :=
  (realPolar_differentialAngular_radial_hasDerivAt hu).congr_of_eventuallyEq
    (realPolar_angular_derivative_eventually_eq_radial hu)

theorem realPolar_hessian_mixed_identity {u : (ℝ×ℝ)→ℝ} {r θ : ℝ} (hr : r≠0)
    (hu : ContDiffAt ℝ 2 u (realPolarPoint r θ)) :
    fderiv ℝ (fderiv ℝ u) (realPolarPoint r θ) (realPolarRadial θ) (realPolarAngular 1 θ)=
      deriv (fun s => deriv (fun y => u (realPolarPoint s y)) θ) r/r-
        deriv (fun y => u (realPolarPoint r y)) θ/r^2 := by
  have ha : realPolarAngular r θ=r • realPolarAngular 1 θ := by
    ext <;> simp only [realPolarAngular,Prod.smul_mk,smul_eq_mul,neg_mul,one_mul] <;> ring
  rw [(realPolar_mixed_radial_hasDerivAt hu).deriv,
    (realPolar_angular_hasDerivAt (hu.differentiableAt (by norm_num))).deriv]
  simp only [ha,map_smul,smul_eq_mul]
  field_simp
  <;> ring

end Steklov.Realization.Analytic
