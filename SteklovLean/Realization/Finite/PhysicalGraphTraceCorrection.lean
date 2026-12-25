module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import SteklovLean.Realization.Finite.GraphMetricNormalization

@[expose] public section

/-! The conformal correction evaluated on the actual height graph. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite


/-- The actual raw trace in the constructed orthonormal graph frame is
the inverse-Gram trace of the height graph. -/
theorem horizontalEndGraphPoint_normalized_trace
    {f : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {z : ℂ} (hz : z ∈ s) :
    let D := fderiv ℝ f z
    let a := graphMetricNormalizingEquiv D 1
    let b := graphMetricNormalizingEquiv D Complex.I
    let n := heightGraphUnitNormal D
    inner ℝ n ((fderiv ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z a) a) +
      inner ℝ n ((fderiv ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z b) b) =
        heightGraphMeanCurvatureTrace f z := by
  dsimp only
  let D := fderiv ℝ f z
  let H := fderiv ℝ (fderiv ℝ f) z
  let B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v w => H v w / ‖heightGraphNormal D‖)
    (by intros; simp [map_add, add_div])
    (by intros; simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp [map_add, add_div])
    (by intros; simp only [map_smul, smul_eq_mul]; ring)
  have he (v w : ℂ) :
      inner ℝ (heightGraphUnitNormal D)
        ((fderiv ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z v) w) = B w v := by
    dsimp only [B, LinearMap.mk₂_apply]
    have hd : DifferentiableAt ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z :=
      (((horizontalEndGraphPoint_contDiffOn hf).contDiffAt (hs.mem_nhds hz)).fderiv_right
        (m := ∞) (by simp)).differentiableAt (by simp)
    have hh := horizontalEndGraphPoint_normal_secondDerivative hs hf hz w v
    rw [heightHessian_slice_eq hs hf hz] at hh
    rw [fderiv_clm_apply hd (differentiableAt_const w)] at hh
    have hsym := ((hf.contDiffAt (hs.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq v w
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] at hh
    rw [hsym] at hh
    simpa [D, H] using hh
  have he' (v w : ℂ) :
      inner ℝ (heightGraphUnitNormal D)
        ((fderiv ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z v) w) =
          H v w / ‖heightGraphNormal D‖ := by
    rw [he]
    have hsym := ((hf.contDiffAt (hs.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq w v
    exact congrArg (fun x : ℝ => x / ‖heightGraphNormal D‖) hsym
  change inner ℝ (heightGraphUnitNormal D)
      ((fderiv ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z
        (graphMetricNormalizingEquiv D 1)) (graphMetricNormalizingEquiv D 1)) +
    inner ℝ (heightGraphUnitNormal D)
      ((fderiv ℝ (fderiv ℝ (horizontalEndGraphPoint f)) z
        (graphMetricNormalizingEquiv D Complex.I)) (graphMetricNormalizingEquiv D Complex.I)) = _
  rw [he', he']
  have ht := graphNormalizing_bilinear_trace D (LinearMap.id : ℂ →ₗ[ℝ] ℂ) B
  change H (graphMetricNormalizingEquiv D 1) (graphMetricNormalizingEquiv D 1) / _ +
    H (graphMetricNormalizingEquiv D Complex.I) (graphMetricNormalizingEquiv D Complex.I) / _ =
      ∑ i : Fin 2, ∑ j : Fin 2, (heightGraphMetricMatrix D)⁻¹ i j *
        (H (complexCartesianVector i) (complexCartesianVector j) / _) at ht
  rw [ht]
  unfold heightGraphMeanCurvatureTrace
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [heightGraphSecondFormMatrix_eq hs hf hz]


end SteklovLean.Realization.Finite


