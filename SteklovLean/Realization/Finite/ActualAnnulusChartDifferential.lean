module

public import SteklovLean.Realization.Finite.ArticleActualAnnulusChart

@[expose] public section

/-! Differential of the marked chart on the actual annulus. -/
noncomputable section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite

/-- Linear map of the inverse marked frame, expressed in the original
ambient coordinates. -/
def articleAnnulusInverseFrameLinear (c θ p : ℝ) :
    ExteriorAmbient →L[ℝ] ExteriorAmbient :=
  (articleHalfRecenteringQTransposeLinearIsometryEquiv
    (articleAnnulusBoundaryChartDisplacement c) p).toContinuousLinearMap.comp
      (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm.toContinuousLinearMap

theorem articleAnnulusInverseFrameLinear_apply (c θ p : ℝ) (X : ExteriorAmbient) :
    articleAnnulusInverseFrameLinear c θ p X =
      (articleAnnulusHalfCenterFrame c θ p).symm X := rfl

/-- At the marked point the inverse sphere chart contributes the identity.
The only remaining differential is the actual inverse frame. -/
theorem articleActualAnnulusChart_time_hasDerivAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (θ p : ℝ) :
    HasDerivAt (fun t => articleActualAnnulusChart c θ p t θ)
      (articleAnnulusInverseFrameLinear c θ p
        (annulusTimeVector c (Real.artanh c) θ)) (Real.artanh c) := by
  let L := articleAnnulusInverseFrameLinear c θ p
  have h0 : L (annulusPosition c (Real.artanh c) θ) = sphereChartXAxis :=
    (articleAnnulusInverseFrameLinear_apply c θ p _).trans
      (articleAnnulusHalfCenterFrame_symm_center hc hc1 θ p)
  have hd : HasFDerivAt sphereChartInverse (ContinuousLinearMap.id ℝ ExteriorAmbient)
      (L (annulusPosition c (Real.artanh c) θ)) := by
    rw [h0, ← sphereChartInverse_fderiv_XAxis]
    exact ((sphereChartInverse_contDiffAt_of_not_southPole sphereChartXAxis
      (by
        intro he
        have hh := congrArg (fun X : ExteriorAmbient => X.ofLp 0) he
        norm_num [sphereChartXAxis] at hh)).differentiableAt (by simp )).hasFDerivAt
  have h := hd.comp_hasDerivAt (Real.artanh c) (L.hasFDerivAt.comp_hasDerivAt _ (annulus_time_derivative c _ θ))
  simpa only [Function.comp_def, ContinuousLinearMap.id_apply, L,
    articleAnnulusInverseFrameLinear_apply, articleActualAnnulusChart] using h

/-- Angular differential of the actual marked chart at its centre. -/
theorem articleActualAnnulusChart_angle_hasDerivAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (θ p : ℝ) :
    HasDerivAt (fun φ => articleActualAnnulusChart c θ p (Real.artanh c) φ)
      (articleAnnulusInverseFrameLinear c θ p
        (annulusAngleVector c (Real.artanh c) θ)) θ := by
  let L := articleAnnulusInverseFrameLinear c θ p
  have h0 : L (annulusPosition c (Real.artanh c) θ) = sphereChartXAxis :=
    (articleAnnulusInverseFrameLinear_apply c θ p _).trans
      (articleAnnulusHalfCenterFrame_symm_center hc hc1 θ p)
  have hd : HasFDerivAt sphereChartInverse (ContinuousLinearMap.id ℝ ExteriorAmbient)
      (L (annulusPosition c (Real.artanh c) θ)) := by
    rw [h0, ← sphereChartInverse_fderiv_XAxis]
    exact ((sphereChartInverse_contDiffAt_of_not_southPole sphereChartXAxis
      (by
        intro he
        have hh := congrArg (fun X : ExteriorAmbient => X.ofLp 0) he
        norm_num [sphereChartXAxis] at hh)).differentiableAt (by simp)).hasFDerivAt
  have h := hd.comp_hasDerivAt θ (L.hasFDerivAt.comp_hasDerivAt _
    (annulus_angle_derivative c _ θ))
  simpa only [Function.comp_def, ContinuousLinearMap.id_apply, L,
    articleAnnulusInverseFrameLinear_apply, articleActualAnnulusChart] using h

/-- The radial differential is exactly the first chart axis with speed c. -/
theorem articleActualAnnulusChart_time_derivative_eq {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (θ p : ℝ) :
    HasDerivAt (fun t => articleActualAnnulusChart c θ p t θ)
      (c • sphereChartXAxis) (Real.artanh c) := by
  have hv : annulusTimeVector c (Real.artanh c) θ =
      c • annulusPosition c (Real.artanh c) θ := by
    have h := annulus_boundary_conormal hc hc1 θ
    have h' := congrArg (fun X : ExteriorAmbient => (-c) • X) h
    simpa [smul_smul, ne_of_gt hc, neg_smul] using h'
  have h := articleActualAnnulusChart_time_hasDerivAt hc hc1 θ p
  rw [hv, map_smul, articleAnnulusInverseFrameLinear_apply,
    articleAnnulusHalfCenterFrame_symm_center hc hc1] at h
  exact h

/-- The angular tangent of the original boundary circle is the azimuthal
rotation of the unit angular axis, with speed c. -/
theorem annulusAngleVector_boundary_eq_rotation {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (θ : ℝ) :
    annulusAngleVector c (Real.artanh c) θ = c •
      (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle))
        (EuclideanSpace.single 1 1) := by
  ext i
  fin_cases i <;> simp [annulusAngleVector, annulusRadius_boundary hc hc1,
    articleAnnulusAzimuthRotationLinearIsometryEquiv,
    articleAnnulusAzimuthRotationLinearIsometry,
    articleAnnulusAzimuthRotationLinearMap, articleAnnulusAzimuthRotation,
    Real.Angle.cos_coe, Real.Angle.sin_coe]


/-- The unrotated tangent plane in the marked chart has the two coordinate
axes as its actual tangent directions. -/
theorem articleActualAnnulusChart_angle_derivative_zero_slope {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    HasDerivAt (fun φ => articleActualAnnulusChart c θ 0 (Real.artanh c) φ)
      (c • EuclideanSpace.single 1 1) θ := by
  let m := articleAnnulusBoundaryChartDisplacement c
  let T := articleHalfRecenteringQTransposeLinearIsometryEquiv m 0
  let R := articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)
  have hcol : articleHalfRecenteringQColumn1 m 0 = EuclideanSpace.single 1 1 := by
    simp [articleHalfRecenteringQColumn1]
  have hT : T (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    calc
      T (EuclideanSpace.single 1 1) = T (articleHalfRecenteringQColumn1 m 0) := by rw [hcol]
      _ = EuclideanSpace.single 1 1 := (articleHalfRecenteringQTranspose_inverse_on_columns m 0).2.1
  have hL : articleAnnulusInverseFrameLinear c θ 0
      (R (EuclideanSpace.single 1 1)) = EuclideanSpace.single 1 1 := by
    change T (R.symm (R (EuclideanSpace.single 1 1))) = _
    rw [R.symm_apply_apply, hT]
  have h := articleActualAnnulusChart_angle_hasDerivAt hc hc1 θ 0
  rw [annulusAngleVector_boundary_eq_rotation hc hc1, map_smul, hL] at h
  exact h


end SteklovLean.Realization.Finite


