module

public import SteklovLean.Realization.Finite.AnnulusPhysicalGraph
public import SteklovLean.Realization.Finite.ArticlePregluingActualHalfCenterFrame

@[expose] public section

/-! The literal vertical chart of the actual rotational annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite

/-- The actual annulus in the marked half-centre sphere chart. The frame
uses the original angle and the tangent slope used in recentering. -/
def articleActualAnnulusChart (c θ p t φ : ℝ) : ExteriorAmbient :=
  sphereChartInverse ((articleAnnulusHalfCenterFrame c θ p).symm
    (annulusPosition c t φ))

theorem articleAnnulusHalfCenterFrame_norm (c θ p : ℝ) (X : ExteriorAmbient) :
    ‖articleAnnulusHalfCenterFrame c θ p X‖ = ‖X‖ := by
  change ‖(articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle))
    ((articleHalfRecenteringQTransposeLinearIsometryEquiv
      (articleAnnulusBoundaryChartDisplacement c) p).symm X)‖ = ‖X‖
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

theorem articleAnnulusHalfCenterFrame_symm_norm (c θ p : ℝ) (X : ExteriorAmbient) :
    ‖(articleAnnulusHalfCenterFrame c θ p).symm X‖ = ‖X‖ := by
  rw [← articleAnnulusHalfCenterFrame_norm c θ p
    ((articleAnnulusHalfCenterFrame c θ p).symm X)]
  simp

theorem articleActualAnnulusChart_center {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (θ p : ℝ) : articleActualAnnulusChart c θ p (Real.artanh c) θ = 0 := by
  have he : annulusPosition c (Real.artanh c) θ = articleAnnulusBoundaryCenter c (θ : Real.Angle) := by
    change _ = annulusCylinderPosition c (_, (θ : AddCircle (2*Real.pi)))
    rw [annulusCylinderPosition_coe]
  rw [articleActualAnnulusChart, he, ← articleAnnulusHalfCenterFrame_maps_chart_axis hc hc1 θ p]
  simp [sphereChartInverse, sphereChartInverseNumerator, sphereChartXAxis]


theorem articleActualAnnulusChart_boundary_axis {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (θ p φ : ℝ) :
    (articleActualAnnulusChart c θ p (Real.artanh c) φ).ofLp 0 = 0 := by
  have hn : ‖annulusPosition c (Real.artanh c) φ‖ ^ 2 = 1 := by
    rw [annulusPosition_norm_sq c hc hc1, annulusRadius_boundary hc hc1,
      annulusHeight_boundary, Real.sq_sqrt (by nlinarith : 0 ≤ 1-c^2)]
    ring
  rw [articleActualAnnulusChart, sphereChartInverse_axis_coord,
    articleAnnulusHalfCenterFrame_symm_norm, hn]
  ring

/-- The marked frame sends the chart axis to the original real-angle
parameter point of the annulus. -/
theorem articleAnnulusHalfCenterFrame_symm_center {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ p : ℝ) :
    (articleAnnulusHalfCenterFrame c θ p).symm (annulusPosition c (Real.artanh c) θ) =
      sphereChartXAxis := by
  have he : annulusPosition c (Real.artanh c) θ = articleAnnulusBoundaryCenter c (θ : Real.Angle) := by
    change _ = annulusCylinderPosition c (_, (θ : AddCircle (2*Real.pi)))
    rw [annulusCylinderPosition_coe]
  rw [he, ← articleAnnulusHalfCenterFrame_maps_chart_axis hc hc1 θ p]
  exact (articleAnnulusHalfCenterFrame c θ p).symm_apply_apply _

theorem articleActualAnnulusChart_contDiffAt_center {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ p : ℝ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => articleActualAnnulusChart c θ p q.1 q.2)
      (Real.artanh c, θ) := by
  have hm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => annulusPosition c q.1 q.2) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition, annulusCoordinates, annulusRadius, annulusHeight] <;> fun_prop
  have hf : ContDiff ℝ ∞ (fun X : ExteriorAmbient =>
      (articleAnnulusHalfCenterFrame c θ p).symm X) :=
    (articleAnnulusHalfCenterFrame c θ p).symm.toAffineIsometry.toContinuousAffineMap.contDiff
  have he : (articleAnnulusHalfCenterFrame c θ p).symm
      (annulusPosition c (Real.artanh c) θ) + sphereChartXAxis ≠ 0 := by
    rw [articleAnnulusHalfCenterFrame_symm_center hc hc1]
    intro hh
    have hh' := congrArg (fun X : ExteriorAmbient => X.ofLp 0) hh
    norm_num [sphereChartXAxis] at hh'
  exact ((sphereChartInverse_contDiffAt_of_not_southPole _ he).of_le (by simp)).comp
    (Real.artanh c,θ) (hf.contDiffAt.comp _ hm.contDiffAt)

/-- The defining-function identity in the actual marked chart. -/
theorem articleActualAnnulusChart_axis_eq (c θ p t φ : ℝ) :
    (articleActualAnnulusChart c θ p t φ).ofLp 0 =
      (2 / ‖(articleAnnulusHalfCenterFrame c θ p).symm
        (annulusPosition c t φ) + sphereChartXAxis‖^2) *
        (‖annulusPosition c t φ‖^2 - 1) := by
  rw [articleActualAnnulusChart, sphereChartInverse_axis_coord,
    articleAnnulusHalfCenterFrame_symm_norm]


end SteklovLean.Realization.Finite


