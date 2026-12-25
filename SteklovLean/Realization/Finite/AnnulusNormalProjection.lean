module

public import SteklovLean.MazetMendesNormalProjection
public import SteklovLean.Realization.Finite.AnnulusNormalCurvature
public import SteklovLean.Realization.Finite.AnnulusSecondFundamental

@[expose] public section

/-! Actual normal projection and second fundamental form on the shifted
article immersion. The normal is shown perpendicular to its full tangent image.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite
open MazetMendesProfiles MazetMendesParametrization MazetMendesSecondDerivatives
open MazetMendesUnitNormal MazetMendesManifoldDifferential
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open HigherCodimensionImmersionPullbackMetric
open FraserSargentProperEmbedding (HalfCylinder)

variable (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
local notation "F" => annulusC2Immersion c hc hc1
local notation "x" => extChartAt (𝓡∂ 2) p p

def annulusGeometricNormal : Ambient := normal (Real.arccos c) (x 0) (x 1)

theorem annulusGeometricNormal_mem : annulusGeometricNormal c p ∈ (tangentImage F p)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨v,rfl⟩
  rw [real_inner_comm]
  change inner ℝ (normal (Real.arccos c) (x 0) (x 1)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient)
    (annulusCylinderPosition c) p v) = 0
  rw [annulusCylinderPosition_mfderiv hc hc1]
  change inner ℝ (normal (Real.arccos c) (x 0) (x 1))
    (fderiv ℝ (fun y : MazetMendesHalfCylinder.Model2 => position (Real.arccos c) (y 0) (y 1)) x
      (show MazetMendesHalfCylinder.Model2 from v)) = 0
  rw [reading_fderiv, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_time, inner_angle]
  simp

theorem annulus_normalComponent_unitNormal : normalComponent F p (annulusGeometricNormal c p) = annulusGeometricNormal c p := by
  exact Submodule.starProjection_eq_self_iff.mpr (annulusGeometricNormal_mem c hc hc1 p)

theorem annulus_normalComponent_timeVector : normalComponent F p (timeVector (Real.arccos c) (x 0) (x 1)) = 0 := by
  have he : ambientDifferential F p (EuclideanSpace.single 0 1) = timeVector (Real.arccos c) (x 0) (x 1) := by
    change mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (annulusCylinderPosition c) p _ = _
    rw [annulusCylinderPosition_mfderiv hc hc1]
    change fderiv ℝ (fun y : MazetMendesHalfCylinder.Model2 => position (Real.arccos c) (y 0) (y 1)) x
      (EuclideanSpace.single 0 1) = _
    rw [reading_fderiv]
    simp
  rw [← he]
  exact normalComponent_ambientDifferential F p _

theorem annulus_normalComponent_secondVector :
    normalComponent F p (secondVector (Real.arccos c) (x 0) (x 1)) = -scale (Real.arccos c) • annulusGeometricNormal c p := by
  have hx : 0 ≤ x 0 := (chartAt (EuclideanHalfSpace 2) p p).property
  rw [MazetMendesNormalProjection.secondVector_decomposition (Real.arccos c) _ _ (MazetMendesParametrization.radius_pos (Real.arccos_nonneg c) (Real.arccos_lt_pi_div_two.mpr hc) hx).ne', map_sub, map_smul,
    map_smul, annulus_normalComponent_timeVector]
  change _ - scale (Real.arccos c) • normalComponent F p (annulusGeometricNormal c p) = _
  rw [annulus_normalComponent_unitNormal, smul_zero, zero_sub, neg_smul]

/-- Actual second fundamental form, evaluated on the time coordinate vector. -/
theorem annulus_secondFundamental_time :
    pointwiseSecondFundamentalFormRaw F p (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      -scale (Real.arccos c) • annulusGeometricNormal c p := by
  rw [annulus_pointwiseSecondFundamentalFormRaw_time,
    annulus_normalComponent_secondVector]

theorem annulus_secondFundamental_angle :
    pointwiseSecondFundamentalFormRaw F p (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      scale (Real.arccos c) • annulusGeometricNormal c p := by
  rw [annulus_pointwiseSecondFundamentalFormRaw_angle,
    map_neg, annulus_normalComponent_secondVector, neg_smul, neg_neg]

include hc hc1 in
theorem annulusGeometricNormal_literal :
    annulusGeometricNormal c p = annulusNormal p.1 (extChartAt (𝓡∂ 2) p p 1) := by
  unfold annulusGeometricNormal
  have h0 : extChartAt (𝓡∂ 2) p p 0 = (p.1 : ℝ) - Real.artanh c := rfl
  rw [h0]
  have h := annulusNormal_shift hc hc1 ((p.1 : ℝ) - Real.artanh c)
    (extChartAt (𝓡∂ 2) p p 1)
  simp only [sub_add_cancel] at h
  exact h.symm

include hc in
theorem annulusGeometricNormal_unit :
    inner ℝ (annulusGeometricNormal c p) (annulusGeometricNormal c p) = 1 := by
  unfold annulusGeometricNormal
  apply MazetMendesUnitNormal.inner_self
  exact (radius_pos (Real.arccos_nonneg c) (Real.arccos_lt_pi_div_two.mpr hc)
    (chartAt (EuclideanHalfSpace 2) p p).property).ne'

end SteklovLean.Realization.Finite


