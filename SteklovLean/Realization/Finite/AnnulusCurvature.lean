module

public import SteklovLean.MazetMendesMixedSecondFundamental
public import SteklovLean.Realization.Finite.AnnulusSecondFundamental

@[expose] public section

/-! Curvature norm of the actual article immersion, computed using a proved
complete induced-orthonormal frame and its actual second fundamental form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace BigOperators
namespace SteklovLean.Realization.Finite
open MazetMendesProfiles MazetMendesParametrization MazetMendesHalfCylinder
open MazetMendesLocalThickening
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open HigherCodimensionImmersionSecondFundamentalFormSymmetry
open FraserSargentProperEmbedding (HalfCylinder)
variable (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c))
local notation "F" => annulusC2Immersion c hc hc1
local notation "x" => extChartAt (𝓡∂ 2) p p
local notation "r" => radius (Real.arccos c) (x 0)

include hc hc1 in
theorem annulus_radius_extChart : r = annulusRadius c p.1 := by
  change radius (Real.arccos c) ((p.1 : ℝ) - Real.artanh c) = _
  rw [← annulusRadius_shift hc hc1, sub_add_cancel]

theorem annulus_normalComponent_angleVector : normalComponent F p (angleVector (Real.arccos c) (x 0) (x 1)) = 0 := by
  have he : ambientDifferential F p (EuclideanSpace.single 1 1) = angleVector (Real.arccos c) (x 0) (x 1) := by
    change mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (annulusCylinderPosition c) p _ = _
    rw [annulusCylinderPosition_mfderiv hc hc1]
    change fderiv ℝ (fun y : Model2 => position (Real.arccos c) (y 0) (y 1)) x (EuclideanSpace.single 1 1) = _
    rw [MazetMendesManifoldDifferential.reading_fderiv]
    simp
  rw [← he]
  exact normalComponent_ambientDifferential F p _

theorem annulus_secondFundamental_mixed :
    pointwiseSecondFundamentalFormRaw F p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 0 := by
  rw [annulus_pointwiseSecondFundamentalFormRaw_eq_readingHessian,
    MazetMendesMixedSecondFundamental.readingHessian_mixed (Real.arccos c) x ⟨chartAt (EuclideanHalfSpace 2) p p,rfl⟩]
  have hx : 0 ≤ x 0 := (chartAt (EuclideanHalfSpace 2) p p).property
  rw [MazetMendesMixedSecondFundamental.mixedVector_eq_tangent (Real.arccos c) _ _ (radius_pos (Real.arccos_nonneg c) (Real.arccos_lt_pi_div_two.mpr hc) hx).ne', map_smul,
    annulus_normalComponent_angleVector, smul_zero]
/-- Rescale the actual tangent coordinate annulusCurvatureFrame using the induced metric. -/
def annulusCurvatureFrame (i : Fin 2) : Model2 := r⁻¹ • EuclideanSpace.single i 1

theorem annulusCurvatureFrame_metric (i j : Fin 2) :
    pullbackInner F p (annulusCurvatureFrame c p i) (annulusCurvatureFrame c p j) = if i=j then 1 else 0 := by
  have hr : radius (Real.arccos c) ((chartAt (EuclideanHalfSpace 2) p p).val 0) ≠ 0 := (radius_pos (Real.arccos_nonneg c) (Real.arccos_lt_pi_div_two.mpr hc) (chartAt (EuclideanHalfSpace 2) p p).property).ne'
  rw [annulusC2Immersion_pullbackInner hc hc1, ← annulus_radius_extChart c hc hc1 p]
  fin_cases i <;> fin_cases j <;> simp [annulusCurvatureFrame] <;> field_simp


theorem annulus_secondFundamental_mixed_reverse :
    pointwiseSecondFundamentalFormRaw F p (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) = 0 := by
  have h := pointwiseSecondFundamentalForm_symm F p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have hv := congrArg (fun z : (tangentImage F p)ᗮ => (z : Ambient)) h
  change pointwiseSecondFundamentalFormRaw F p (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
    pointwiseSecondFundamentalFormRaw F p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) at hv
  rw [hv, annulus_secondFundamental_mixed]

theorem annulus_form_frame (i j : Fin 2) :
    pointwiseSecondFundamentalFormRaw F p (annulusCurvatureFrame c p i) (annulusCurvatureFrame c p j) =
      (r⁻¹*r⁻¹) • pointwiseSecondFundamentalFormRaw F p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  change pointwiseSecondFundamentalFormRaw F p
    (r⁻¹ • (show TangentSpace (𝓡∂ 2) p from EuclideanSpace.single i 1))
    (r⁻¹ • (show TangentSpace (𝓡∂ 2) p from EuclideanSpace.single j 1)) = _
  rw [pointwiseSecondFundamentalFormRaw_smul]
  simp only [smul_apply,map_smul,smul_smul]


end SteklovLean.Realization.Finite


