module

public import SteklovLean.Realization.Finite.ArticleBridgeRecenteringChart
public import SteklovLean.Realization.Finite.ArticlePregluingGapPatchSeparation

@[expose] public section

/-! Identify the source's half-centre frame with the actual boundary point
of the rotational annulus. -/

noncomputable section
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite

/-- The vertical stereographic chart coordinate of the rotational annulus's
boundary circle, expressed in the exact article sphere chart. -/
def articleAnnulusBoundaryChartDisplacement (c : ℝ) : ℝ :=
  2 * Real.sqrt (1 - c ^ 2) / (1 + c)

/-- Exact Euclidean coordinates of an actual boundary point of the
rotational annulus, using the angle quotient itself. -/
theorem articleAnnulusBoundaryCenter_coordinates
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : Real.Angle) :
    articleAnnulusBoundaryCenter c θ = WithLp.toLp 2 ![
    annulusRadius c (Real.artanh c) * Real.Angle.cos θ,
    annulusRadius c (Real.artanh c) * Real.Angle.sin θ,
      annulusHeight c (Real.artanh c)] := by
  unfold articleAnnulusBoundaryCenter
  have hθ : ((θ.toReal : ℝ) : AddCircle (2 * Real.pi)) = θ :=
    Real.Angle.coe_toReal θ
  conv_lhs => rw [← hθ]
  rw [annulusCylinderPosition_coe]
  rw [annulusPosition, annulusCoordinates]
  rw [Real.Angle.cos_toReal θ, Real.Angle.sin_toReal θ]


/-- The article half-centre frame's meridional rotation carries the sphere
chart axis to the actual annulus boundary point at angle zero. -/
theorem articleAnnulusBoundaryChartDisplacement_sphereChart
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    sphereChart (articleAnnulusBoundaryChartDisplacement c •
      EuclideanSpace.single 2 1) = articleAnnulusBoundaryCenter c 0 := by
  let m := articleAnnulusBoundaryChartDisplacement c
  have hplus : 1 + c ≠ 0 := by positivity
  have hroot : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hmSq : m ^ 2 / 4 = (1 - c) / (1 + c) := by
    dsimp [m, articleAnnulusBoundaryChartDisplacement]
    field_simp [hplus]
    rw [hroot]
    ring
  have hmDen : 1 + m ^ 2 / 4 = 2 / (1 + c) := by
    rw [hmSq]
    field_simp [hplus]
    ring
  have hfirst : articleHalfRecenteringCandidateFirst m = c := by
    unfold articleHalfRecenteringCandidateFirst
    rw [hmSq]
    field_simp [hplus]
    ring
  have hsine : articleHalfRecenteringCandidateSine m = Real.sqrt (1 - c ^ 2) := by
    unfold articleHalfRecenteringCandidateSine
    rw [hmDen]
    dsimp [m, articleAnnulusBoundaryChartDisplacement]
    field_simp [hplus]
  have hfirst' : articleHalfRecenteringCandidateFirst
      (articleAnnulusBoundaryChartDisplacement c) = c := by
    simpa [m] using hfirst
  have hsine' : articleHalfRecenteringCandidateSine
      (articleAnnulusBoundaryChartDisplacement c) = Real.sqrt (1 - c ^ 2) := by
    simpa [m] using hsine
  rw [articleHalfRecenteringSphereChart_markedPoint]
  rw [articleAnnulusBoundaryCenter_coordinates hc hc1 0,
    annulusRadius_boundary hc hc1, annulusHeight_boundary]
  ext i
  fin_cases i <;>
    simp [articleHalfRecenteringQColumn0, sphereChartXAxis,
      EuclideanSpace.single, hfirst', hsine']

/-- The azimuthal rotation of ambient Euclidean three-space in the actual
annulus angle coordinate. -/
def articleAnnulusAzimuthRotation (θ : Real.Angle) (X : ExteriorAmbient) :
    ExteriorAmbient :=
  WithLp.toLp 2 ![
    Real.Angle.cos θ * X.ofLp 0 - Real.Angle.sin θ * X.ofLp 1,
    Real.Angle.sin θ * X.ofLp 0 + Real.Angle.cos θ * X.ofLp 1,
    X.ofLp 2]

def articleAnnulusAzimuthRotationLinearMap (θ : Real.Angle) :
    ExteriorAmbient →ₗ[ℝ] ExteriorAmbient where
  toFun := articleAnnulusAzimuthRotation θ
  map_add' X Y := by
    ext i
    fin_cases i <;> simp [articleAnnulusAzimuthRotation] <;> ring
  map_smul' a X := by
    ext i
    fin_cases i <;> simp [articleAnnulusAzimuthRotation] <;> ring

theorem articleAnnulusAzimuthRotation_norm_sq (θ : Real.Angle)
    (X : ExteriorAmbient) :
    ‖articleAnnulusAzimuthRotation θ X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [sphereChart_norm_sq_coords, sphereChart_norm_sq_coords]
  simp only [articleAnnulusAzimuthRotation, WithLp.ofLp_toLp]
  calc
    (Real.Angle.cos θ * X.ofLp 0 - Real.Angle.sin θ * X.ofLp 1) ^ 2 +
        (Real.Angle.sin θ * X.ofLp 0 + Real.Angle.cos θ * X.ofLp 1) ^ 2 +
        X.ofLp 2 ^ 2 =
      (Real.Angle.cos θ ^ 2 + Real.Angle.sin θ ^ 2) *
        (X.ofLp 0 ^ 2 + X.ofLp 1 ^ 2) + X.ofLp 2 ^ 2 := by ring
    _ = X.ofLp 0 ^ 2 + X.ofLp 1 ^ 2 + X.ofLp 2 ^ 2 := by
      rw [Real.Angle.cos_sq_add_sin_sq]
      ring

def articleAnnulusAzimuthRotationLinearIsometry (θ : Real.Angle) :
    ExteriorAmbient →ₗᵢ[ℝ] ExteriorAmbient where
  toLinearMap := articleAnnulusAzimuthRotationLinearMap θ
  norm_map' X := by
    have h : ‖articleAnnulusAzimuthRotationLinearMap θ X‖ ^ 2 = ‖X‖ ^ 2 := by
      simpa [articleAnnulusAzimuthRotationLinearMap] using
        articleAnnulusAzimuthRotation_norm_sq θ X
    nlinarith [h, norm_nonneg (articleAnnulusAzimuthRotationLinearMap θ X),
      norm_nonneg X]

noncomputable def articleAnnulusAzimuthRotationLinearIsometryEquiv
    (θ : Real.Angle) : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient :=
  LinearIsometryEquiv.ofSurjective (articleAnnulusAzimuthRotationLinearIsometry θ)
    ((LinearMap.injective_iff_surjective).mp
      (articleAnnulusAzimuthRotationLinearIsometry θ).injective)


/-- In the article angle coordinate, azimuthal rotation sends the reference
meridional annulus point to the exact boundary center at angle `θ`. -/
theorem articleAnnulusAzimuthRotation_sphereChart_boundaryCenter
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : Real.Angle) :
    articleAnnulusAzimuthRotationLinearIsometryEquiv θ
      (sphereChart (articleAnnulusBoundaryChartDisplacement c •
        EuclideanSpace.single 2 1)) = articleAnnulusBoundaryCenter c θ := by
  rw [articleAnnulusBoundaryChartDisplacement_sphereChart hc hc1]
  rw [articleAnnulusBoundaryCenter_coordinates hc hc1 0,
    articleAnnulusBoundaryCenter_coordinates hc hc1 θ,
    annulusRadius_boundary hc hc1, annulusHeight_boundary]
  ext i
  fin_cases i <;>
    simp [articleAnnulusAzimuthRotationLinearIsometryEquiv,
      articleAnnulusAzimuthRotationLinearIsometry,
      articleAnnulusAzimuthRotationLinearMap,
      articleAnnulusAzimuthRotation] <;> ring

/-- The actual source half-centre affine frame is obtained by undoing the
displayed article recentering transpose and then placing its meridian at the
selected point of the rotational annulus. Its center identity is exact. -/
noncomputable def articleAnnulusHalfCenterFrame (c θ p : ℝ) :
    ExteriorAmbient ≃ᵃⁱ[ℝ] ExteriorAmbient :=
  ((articleHalfRecenteringQTransposeLinearIsometryEquiv
      (articleAnnulusBoundaryChartDisplacement c) p).symm.trans
    (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle))).toAffineIsometryEquiv

theorem articleAnnulusHalfCenterFrame_maps_chart_axis
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ p : ℝ) :
    articleAnnulusHalfCenterFrame c θ p sphereChartXAxis =
      articleAnnulusBoundaryCenter c (θ : Real.Angle) := by
  let m := articleAnnulusBoundaryChartDisplacement c
  let P : ExteriorAmbient := m • EuclideanSpace.single 2 1
  let T := articleHalfRecenteringQTransposeLinearIsometryEquiv m p
  have hframe : T (sphereChart P) = sphereChartXAxis := by
    change articleHalfRecenteringQTranspose m p (sphereChart P) = sphereChartXAxis
    rw [show P = m • EuclideanSpace.single 2 1 by rfl,
      articleHalfRecenteringSphereChart_markedPoint]
    exact (articleHalfRecenteringQTranspose_inverse_on_columns m p).1
  have hinverse : T.symm sphereChartXAxis = sphereChart P := by
    calc
      T.symm sphereChartXAxis = T.symm (T (sphereChart P)) := by rw [hframe]
      _ = sphereChart P := T.symm_apply_apply _
  change articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)
      ((articleHalfRecenteringQTransposeLinearIsometryEquiv m p).symm sphereChartXAxis) =
    articleAnnulusBoundaryCenter c (θ : Real.Angle)
  rw [hinverse]
  exact articleAnnulusAzimuthRotation_sphereChart_boundaryCenter hc hc1 _


end SteklovLean.Realization.Finite


