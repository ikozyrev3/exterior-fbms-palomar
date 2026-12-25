module

public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Realization.Finite.SphereChartAlgebra

@[expose] public section

/-! Exact algebra for the half-centre recentering formula in Section 6. This
module verifies that the displayed columns form a positively oriented
orthonormal frame and proves the chart-coordinate shift for the explicit
rotated point; it does not construct the nonlinear graph reparametrization. -/
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite


/-- The first coordinate of the candidate sphere point in the half-centre
recentring calculation, with `m` the vertical displacement. -/
def articleHalfRecenteringCandidateFirst (m : ℝ) : ℝ :=
  (1 - m ^ 2 / 4) / (1 + m ^ 2 / 4)

/-- The sine coordinate of the same candidate sphere point. -/
def articleHalfRecenteringCandidateSine (m : ℝ) : ℝ :=
  m / (1 + m ^ 2 / 4)

/-- Candidate coordinates for the point obtained by applying the transpose of
the source half-centre frame to the chart axis. The frame construction and its
identification with this vector remain separate; this definition records only
the exact coordinate expression used by the inverse-chart computation. -/
def articleHalfRecenteringCandidateAxis (m p : ℝ) : ExteriorAmbient :=
  articleHalfRecenteringCandidateFirst m • sphereChartXAxis +
    (-(p * articleHalfRecenteringCandidateSine m /
        Real.sqrt (1 + p ^ 2))) • EuclideanSpace.single 1 1 +
    (-(articleHalfRecenteringCandidateSine m /
        Real.sqrt (1 + p ^ 2))) • EuclideanSpace.single 2 1

/-- First column of the half-centre rotation displayed in the source. -/
def articleHalfRecenteringQColumn0 (m : ℝ) : ExteriorAmbient :=
  articleHalfRecenteringCandidateFirst m • sphereChartXAxis +
    articleHalfRecenteringCandidateSine m • EuclideanSpace.single 2 1

/-- The in-plane vector `q=(-sin ψ,0,cos ψ)` from the source's half-centre
rotation. -/
def articleHalfRecenteringQMeridian (m : ℝ) : ExteriorAmbient :=
  -(articleHalfRecenteringCandidateSine m) • sphereChartXAxis +
    articleHalfRecenteringCandidateFirst m • EuclideanSpace.single 2 1

/-- Second column of the source's half-centre rotation. -/
def articleHalfRecenteringQColumn1 (m p : ℝ) : ExteriorAmbient :=
  (1 / Real.sqrt (1 + p ^ 2)) • EuclideanSpace.single 1 1 +
    (p / Real.sqrt (1 + p ^ 2)) • articleHalfRecenteringQMeridian m

/-- Third column of the source's half-centre rotation. -/
def articleHalfRecenteringQColumn2 (m p : ℝ) : ExteriorAmbient :=
  (1 / Real.sqrt (1 + p ^ 2)) • articleHalfRecenteringQMeridian m -
    (p / Real.sqrt (1 + p ^ 2)) • EuclideanSpace.single 1 1

/-- The two trigonometric coefficients in the displayed frame lie on the
unit circle. -/
theorem articleHalfRecenteringCandidateCircleIdentity (m : ℝ) :
    articleHalfRecenteringCandidateFirst m ^ 2 +
      articleHalfRecenteringCandidateSine m ^ 2 = 1 := by
  let d : ℝ := 1 + m ^ 2 / 4
  have hd : d ≠ 0 := by dsimp [d]; positivity
  rw [articleHalfRecenteringCandidateFirst, articleHalfRecenteringCandidateSine]
  field_simp [hd]
  ring

/-- Coordinates of the three frame columns from the article, with the
standard Euclidean coordinates ordered as radial, angular, vertical. -/
theorem articleHalfRecenteringQColumn_coordinates (m p : ℝ) :
    (articleHalfRecenteringQColumn0 m).ofLp 0 =
        articleHalfRecenteringCandidateFirst m ∧
    (articleHalfRecenteringQColumn0 m).ofLp 1 = 0 ∧
    (articleHalfRecenteringQColumn0 m).ofLp 2 =
        articleHalfRecenteringCandidateSine m ∧
    (articleHalfRecenteringQColumn1 m p).ofLp 0 =
        -(p * articleHalfRecenteringCandidateSine m /
          Real.sqrt (1 + p ^ 2)) ∧
    (articleHalfRecenteringQColumn1 m p).ofLp 1 =
        1 / Real.sqrt (1 + p ^ 2) ∧
    (articleHalfRecenteringQColumn1 m p).ofLp 2 =
        p * articleHalfRecenteringCandidateFirst m /
          Real.sqrt (1 + p ^ 2) ∧
    (articleHalfRecenteringQColumn2 m p).ofLp 0 =
        -(articleHalfRecenteringCandidateSine m /
          Real.sqrt (1 + p ^ 2)) ∧
    (articleHalfRecenteringQColumn2 m p).ofLp 1 =
        -p / Real.sqrt (1 + p ^ 2) ∧
    (articleHalfRecenteringQColumn2 m p).ofLp 2 =
        articleHalfRecenteringCandidateFirst m /
          Real.sqrt (1 + p ^ 2) := by
  have hq : Real.sqrt (1 + p ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [sq_nonneg p])).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [articleHalfRecenteringQColumn0, articleHalfRecenteringQColumn1,
      articleHalfRecenteringQColumn2, articleHalfRecenteringQMeridian,
      sphereChartXAxis, EuclideanSpace.single,
      articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine] <;>
    field_simp [hq]

/-- The three columns displayed for the source half-centre frame are
orthonormal in the actual Euclidean metric. -/
theorem articleHalfRecenteringQColumns_orthonormal (m p : ℝ) :
    ‖articleHalfRecenteringQColumn0 m‖ ^ 2 = 1 ∧
    ‖articleHalfRecenteringQColumn1 m p‖ ^ 2 = 1 ∧
    ‖articleHalfRecenteringQColumn2 m p‖ ^ 2 = 1 ∧
    inner ℝ (articleHalfRecenteringQColumn0 m)
      (articleHalfRecenteringQColumn1 m p) = 0 ∧
    inner ℝ (articleHalfRecenteringQColumn0 m)
      (articleHalfRecenteringQColumn2 m p) = 0 ∧
    inner ℝ (articleHalfRecenteringQColumn1 m p)
      (articleHalfRecenteringQColumn2 m p) = 0 := by
  obtain ⟨h00,h01,h02,h10,h11,h12,h20,h21,h22⟩ :=
    articleHalfRecenteringQColumn_coordinates m p
  have hcs := articleHalfRecenteringCandidateCircleIdentity m
  have hq : Real.sqrt (1 + p ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [sq_nonneg p])).ne'
  have hq2 : Real.sqrt (1 + p ^ 2) ^ 2 = 1 + p ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg p])
  have hn0 : ‖articleHalfRecenteringQColumn0 m‖ ^ 2 = 1 := by
    rw [sphereChart_norm_sq_coords, h00, h01, h02]
    nlinarith [hcs]
  have hn1 : ‖articleHalfRecenteringQColumn1 m p‖ ^ 2 = 1 := by
    rw [sphereChart_norm_sq_coords, h10, h11, h12]
    field_simp [hq]
    rw [hq2]
    nlinarith [hcs]
  have hn2 : ‖articleHalfRecenteringQColumn2 m p‖ ^ 2 = 1 := by
    rw [sphereChart_norm_sq_coords, h20, h21, h22]
    field_simp [hq]
    rw [hq2]
    nlinarith [hcs]
  have h01' : inner ℝ (articleHalfRecenteringQColumn0 m)
      (articleHalfRecenteringQColumn1 m p) = 0 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, h00, h01, h02, h10, h11, h12,
      RCLike.inner_apply, conj_trivial]
    field_simp [hq]
    ring
  have h02' : inner ℝ (articleHalfRecenteringQColumn0 m)
      (articleHalfRecenteringQColumn2 m p) = 0 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, h00, h01, h02, h20, h21, h22,
      RCLike.inner_apply, conj_trivial]
    field_simp [hq]
    ring
  have h12' : inner ℝ (articleHalfRecenteringQColumn1 m p)
      (articleHalfRecenteringQColumn2 m p) = 0 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, h10, h11, h12, h20, h21, h22,
      RCLike.inner_apply, conj_trivial]
    field_simp [hq]
    rw [hq2]
    linear_combination p * hcs
  exact ⟨hn0, hn1, hn2, h01', h02', h12'⟩


/-- The coordinate formula for the transpose of the matrix whose columns are
the three vectors displayed in the source. Their orthonormality and positive
orientation are proved above. -/
def articleHalfRecenteringQTranspose (m p : ℝ) (X : ExteriorAmbient) : ExteriorAmbient :=
  (inner ℝ X (articleHalfRecenteringQColumn0 m)) • sphereChartXAxis +
    (inner ℝ X (articleHalfRecenteringQColumn1 m p)) • EuclideanSpace.single 1 1 +
    (inner ℝ X (articleHalfRecenteringQColumn2 m p)) • EuclideanSpace.single 2 1

/-- The actual half-centre recentering map in the article's stereographic
coordinates: conjugate the verified frame transpose by the literal sphere
chart and its explicit inverse. -/
def articleHalfRecenteringMap (m p : ℝ) (X : ExteriorAmbient) : ExteriorAmbient :=
  sphereChartInverse
    (articleHalfRecenteringQTranspose m p (sphereChart X))

/-- The chart sends the marked vertical displacement `(0,0,m)` to the first
column of the article's half-centre frame. -/
theorem articleHalfRecenteringSphereChart_markedPoint (m : ℝ) :
    sphereChart (m • EuclideanSpace.single 2 1) =
      articleHalfRecenteringQColumn0 m := by
  have h0 : (m • EuclideanSpace.single 2 1 : ExteriorAmbient).ofLp 0 = 0 := by
    simp
  have h1 : (m • EuclideanSpace.single 2 1 : ExteriorAmbient).ofLp 1 = 0 := by
    simp
  have h2 : (m • EuclideanSpace.single 2 1 : ExteriorAmbient).ofLp 2 = m := by
    simp
  have hnorm : ‖(m • EuclideanSpace.single 2 1 : ExteriorAmbient)‖ ^ 2 = m ^ 2 := by
    rw [sphereChart_norm_sq_coords, h0, h1, h2]
    ring
  have hden : sphereChartDenom (m • EuclideanSpace.single 2 1 : ExteriorAmbient) =
      1 + m ^ 2 / 4 := by
    simp [sphereChartDenom, h0, hnorm]
  have hdenpos : 0 < 1 + m ^ 2 / 4 := by positivity
  ext i
  fin_cases i
  · change (sphereChart (m • EuclideanSpace.single 2 1)).ofLp 0 =
      (articleHalfRecenteringQColumn0 m).ofLp 0
    rw [sphereChart_axis_coord, hden]
    simp only [h0, hnorm]
    simp [articleHalfRecenteringQColumn0, sphereChartXAxis,
      articleHalfRecenteringCandidateFirst, EuclideanSpace.single]
    field_simp [ne_of_gt hdenpos]
    ring
  · change (sphereChart (m • EuclideanSpace.single 2 1)).ofLp 1 =
      (articleHalfRecenteringQColumn0 m).ofLp 1
    rw [sphereChart_other_coord _ 1 (by decide), hden]
    simp [h1, articleHalfRecenteringQColumn0, sphereChartXAxis,
      EuclideanSpace.single]
  · change (sphereChart (m • EuclideanSpace.single 2 1)).ofLp 2 =
      (articleHalfRecenteringQColumn0 m).ofLp 2
    rw [sphereChart_other_coord _ 2 (by decide), hden]
    simp [h2, articleHalfRecenteringQColumn0, sphereChartXAxis,
      EuclideanSpace.single,
      articleHalfRecenteringCandidateSine]

/-- The transpose-coordinate map of the displayed frame preserves the actual
Euclidean norm for every ambient vector. -/
theorem articleHalfRecenteringQTranspose_norm_sq (m p : ℝ)
    (X : ExteriorAmbient) :
    ‖articleHalfRecenteringQTranspose m p X‖ ^ 2 = ‖X‖ ^ 2 := by
  obtain ⟨h00,h01,h02,h10,h11,h12,h20,h21,h22⟩ :=
    articleHalfRecenteringQColumn_coordinates m p
  have hcs := articleHalfRecenteringCandidateCircleIdentity m
  have hq : Real.sqrt (1 + p ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [sq_nonneg p])).ne'
  have hq2 : Real.sqrt (1 + p ^ 2) ^ 2 = 1 + p ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg p])
  have hc0 : inner ℝ X (articleHalfRecenteringQColumn0 m) =
      X.ofLp 0 * articleHalfRecenteringCandidateFirst m +
        X.ofLp 2 * articleHalfRecenteringCandidateSine m := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, h00, h01, h02,
      RCLike.inner_apply, conj_trivial]
    ring
  have hc1 : inner ℝ X (articleHalfRecenteringQColumn1 m p) =
      (-(p * articleHalfRecenteringCandidateSine m) * X.ofLp 0 +
        X.ofLp 1 + p * articleHalfRecenteringCandidateFirst m * X.ofLp 2) /
          Real.sqrt (1 + p ^ 2) := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, h10, h11, h12,
      RCLike.inner_apply, conj_trivial]
    field_simp [hq]
  have hc2 : inner ℝ X (articleHalfRecenteringQColumn2 m p) =
      (-(articleHalfRecenteringCandidateSine m) * X.ofLp 0 -
        p * X.ofLp 1 + articleHalfRecenteringCandidateFirst m * X.ofLp 2) /
          Real.sqrt (1 + p ^ 2) := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_three, h20, h21, h22,
      RCLike.inner_apply, conj_trivial]
    field_simp [hq]
    ring
  have ht0 : (articleHalfRecenteringQTranspose m p X).ofLp 0 =
      inner ℝ X (articleHalfRecenteringQColumn0 m) := by
    simp [articleHalfRecenteringQTranspose, sphereChartXAxis,
      EuclideanSpace.single]
  have ht1 : (articleHalfRecenteringQTranspose m p X).ofLp 1 =
      inner ℝ X (articleHalfRecenteringQColumn1 m p) := by
    simp [articleHalfRecenteringQTranspose, sphereChartXAxis,
      EuclideanSpace.single]
  have ht2 : (articleHalfRecenteringQTranspose m p X).ofLp 2 =
      inner ℝ X (articleHalfRecenteringQColumn2 m p) := by
    simp [articleHalfRecenteringQTranspose, sphereChartXAxis,
      EuclideanSpace.single]
  rw [sphereChart_norm_sq_coords, sphereChart_norm_sq_coords,
    ht0, ht1, ht2, hc0, hc1, hc2]
  field_simp [hq]
  rw [hq2]
  linear_combination ((1 + p ^ 2) *
    (X.ofLp 0 ^ 2 + X.ofLp 2 ^ 2)) * hcs

/-- The transpose-coordinate map is norm preserving, not merely sphere
preserving for the chart-axis input. -/
theorem articleHalfRecenteringQTranspose_norm (m p : ℝ)
    (X : ExteriorAmbient) :
    ‖articleHalfRecenteringQTranspose m p X‖ = ‖X‖ := by
  have h := articleHalfRecenteringQTranspose_norm_sq m p X
  nlinarith [norm_nonneg (articleHalfRecenteringQTranspose m p X),
    norm_nonneg X]

theorem articleHalfRecenteringQTranspose_add (m p : ℝ)
    (X Y : ExteriorAmbient) :
    articleHalfRecenteringQTranspose m p (X + Y) =
      articleHalfRecenteringQTranspose m p X +
        articleHalfRecenteringQTranspose m p Y := by
  simp [articleHalfRecenteringQTranspose, inner_add_left, add_smul]
  module

theorem articleHalfRecenteringQTranspose_smul (m p a : ℝ)
    (X : ExteriorAmbient) :
    articleHalfRecenteringQTranspose m p (a • X) =
      a • articleHalfRecenteringQTranspose m p X := by
  simp [articleHalfRecenteringQTranspose, inner_smul_left, smul_add,
    smul_smul]

/-- The transpose-coordinate formula as an actual linear endomorphism. -/
def articleHalfRecenteringQTransposeLinearMap (m p : ℝ) :
    ExteriorAmbient →ₗ[ℝ] ExteriorAmbient where
  toFun := articleHalfRecenteringQTranspose m p
  map_add' := articleHalfRecenteringQTranspose_add m p
  map_smul' := articleHalfRecenteringQTranspose_smul m p

/-- The article's transpose-coordinate map is a genuine linear isometric
embedding of ambient Euclidean three-space. -/
def articleHalfRecenteringQTransposeLinearIsometry (m p : ℝ) :
    ExteriorAmbient →ₗᵢ[ℝ] ExteriorAmbient where
  toLinearMap := articleHalfRecenteringQTransposeLinearMap m p
  norm_map' X := articleHalfRecenteringQTranspose_norm m p X

/-- In finite-dimensional ambient three-space the isometric endomorphism is
onto, so the displayed transpose is a genuine linear isometric equivalence. -/
noncomputable def articleHalfRecenteringQTransposeLinearIsometryEquiv
    (m p : ℝ) : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient :=
  LinearIsometryEquiv.ofSurjective
    (articleHalfRecenteringQTransposeLinearIsometry m p)
    ((LinearMap.injective_iff_surjective).mp
      (articleHalfRecenteringQTransposeLinearIsometry m p).injective)

/-- The transpose equivalence sends the three displayed frame columns back to
the standard coordinate axes, so its inverse data agrees with the source
matrix itself. -/
theorem articleHalfRecenteringQTranspose_inverse_on_columns (m p : ℝ) :
    articleHalfRecenteringQTranspose m p
        (articleHalfRecenteringQColumn0 m) = EuclideanSpace.single 0 1 ∧
    articleHalfRecenteringQTranspose m p
        (articleHalfRecenteringQColumn1 m p) = EuclideanSpace.single 1 1 ∧
    articleHalfRecenteringQTranspose m p
        (articleHalfRecenteringQColumn2 m p) = EuclideanSpace.single 2 1 := by
  obtain ⟨hn0,hn1,hn2,h01,h02,h12⟩ :=
    articleHalfRecenteringQColumns_orthonormal m p
  have h00 : inner ℝ (articleHalfRecenteringQColumn0 m)
      (articleHalfRecenteringQColumn0 m) = 1 := by
    rw [real_inner_self_eq_norm_sq, hn0]
  have h11 : inner ℝ (articleHalfRecenteringQColumn1 m p)
      (articleHalfRecenteringQColumn1 m p) = 1 := by
    rw [real_inner_self_eq_norm_sq, hn1]
  have h22 : inner ℝ (articleHalfRecenteringQColumn2 m p)
      (articleHalfRecenteringQColumn2 m p) = 1 := by
    rw [real_inner_self_eq_norm_sq, hn2]
  have h10 : inner ℝ (articleHalfRecenteringQColumn1 m p)
      (articleHalfRecenteringQColumn0 m) = 0 := by
    rw [real_inner_comm]
    exact h01
  have h20 : inner ℝ (articleHalfRecenteringQColumn2 m p)
      (articleHalfRecenteringQColumn0 m) = 0 := by
    rw [real_inner_comm]
    exact h02
  have h21 : inner ℝ (articleHalfRecenteringQColumn2 m p)
      (articleHalfRecenteringQColumn1 m p) = 0 := by
    rw [real_inner_comm]
    exact h12
  refine ⟨?_, ?_, ?_⟩
  · simp [articleHalfRecenteringQTranspose, sphereChartXAxis,
      EuclideanSpace.single, hn0, h01, h02]
  · simp [articleHalfRecenteringQTranspose, sphereChartXAxis,
      EuclideanSpace.single, hn1, h10, h12]
  · simp [articleHalfRecenteringQTranspose, sphereChartXAxis,
      EuclideanSpace.single, hn2, h20, h21]

/-- Applying the transpose of the source's displayed column matrix to the
chart axis gives exactly the candidate coordinates used in the inverse-chart
calculation. -/
theorem articleHalfRecenteringQTranspose_chartAxis (m p : ℝ) :
    articleHalfRecenteringQTranspose m p sphereChartXAxis =
      articleHalfRecenteringCandidateAxis m p := by
  have h0 : inner ℝ sphereChartXAxis (articleHalfRecenteringQColumn0 m) =
      articleHalfRecenteringCandidateFirst m := by
    simp [articleHalfRecenteringQColumn0, sphereChartXAxis,
      articleHalfRecenteringCandidateFirst, articleHalfRecenteringCandidateSine,
      EuclideanSpace.single, PiLp.inner_apply]
  have h1 : inner ℝ sphereChartXAxis (articleHalfRecenteringQColumn1 m p) =
      -(p * articleHalfRecenteringCandidateSine m / Real.sqrt (1 + p ^ 2)) := by
    simp [articleHalfRecenteringQColumn1, articleHalfRecenteringQMeridian,
      sphereChartXAxis, articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine, EuclideanSpace.single,
      PiLp.inner_apply]
    ring
  have h2 : inner ℝ sphereChartXAxis (articleHalfRecenteringQColumn2 m p) =
      -(articleHalfRecenteringCandidateSine m / Real.sqrt (1 + p ^ 2)) := by
    simp [articleHalfRecenteringQColumn2, articleHalfRecenteringQMeridian,
      sphereChartXAxis, articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine, EuclideanSpace.single,
      PiLp.inner_apply]
    ring
  simp [articleHalfRecenteringQTranspose, articleHalfRecenteringCandidateAxis,
    h0, h1, h2]

/-- The candidate point has unit norm, as required for the sphere chart. -/
theorem articleHalfRecenteringCandidateAxis_norm_sq (m p : ℝ) :
    ‖articleHalfRecenteringCandidateAxis m p‖ ^ 2 = 1 := by
  let d : ℝ := 1 + m ^ 2 / 4
  let q : ℝ := Real.sqrt (1 + p ^ 2)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hq : q ≠ 0 := by
    dsimp [q]
    exact (Real.sqrt_pos.2 (by nlinarith [sq_nonneg p])).ne'
  have hq2 : q ^ 2 = 1 + p ^ 2 := by
    dsimp [q]
    exact Real.sq_sqrt (by nlinarith [sq_nonneg p])
  have hcs : articleHalfRecenteringCandidateFirst m ^ 2 +
      articleHalfRecenteringCandidateSine m ^ 2 = 1 := by
    rw [articleHalfRecenteringCandidateFirst, articleHalfRecenteringCandidateSine]
    field_simp [hd]
    ring
  rw [sphereChart_norm_sq_coords]
  simp [articleHalfRecenteringCandidateAxis, sphereChartXAxis,
    articleHalfRecenteringCandidateFirst, articleHalfRecenteringCandidateSine,
    EuclideanSpace.single]
  field_simp [hd, hq]
  rw [hq2]
  nlinarith [hcs]

/-- Exact inverse-chart algebra for the source's stated half-centre origin
shift, conditional on the displayed candidate coordinates. -/
theorem articleHalfRecenteringCandidateAxis_inverse (m p : ℝ) :
    sphereChartInverse (articleHalfRecenteringCandidateAxis m p) =
      (-(m * p / Real.sqrt (1 + p ^ 2))) • EuclideanSpace.single 1 1 +
        (-(m / Real.sqrt (1 + p ^ 2))) • EuclideanSpace.single 2 1 := by
  let d : ℝ := 1 + m ^ 2 / 4
  let q : ℝ := Real.sqrt (1 + p ^ 2)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hqpos : 0 < q := by
    dsimp [q]
    exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg p])
  have hq : q ≠ 0 := hqpos.ne'
  have hfirst : 1 + articleHalfRecenteringCandidateFirst m = 2 / d := by
    rw [articleHalfRecenteringCandidateFirst]
    dsimp [d]
    field_simp [hd]
    ring
  have hnorm := articleHalfRecenteringCandidateAxis_norm_sq m p
  have hden : ‖articleHalfRecenteringCandidateAxis m p + sphereChartXAxis‖ ^ 2 =
      4 / d := by
    rw [sphereChart_addXAxis_norm_sq, hnorm]
    have hx0 : (articleHalfRecenteringCandidateAxis m p).ofLp 0 =
        articleHalfRecenteringCandidateFirst m := by
      simp [articleHalfRecenteringCandidateAxis, sphereChartXAxis]
    rw [hx0]
    calc
      1 + 2 * articleHalfRecenteringCandidateFirst m + 1 =
          2 * (1 + articleHalfRecenteringCandidateFirst m) := by ring
      _ = 4 / d := by rw [hfirst]; ring
  have hcoord0 :
      (sphereChartInverse (articleHalfRecenteringCandidateAxis m p)).ofLp 0 = 0 := by
    rw [sphereChartInverse_axis_coord, hnorm]
    simp
  have hcoord1 :
      (sphereChartInverse (articleHalfRecenteringCandidateAxis m p)).ofLp 1 =
        -(m * p / q) := by
    rw [sphereChartInverse_first_transverse_coord, hden]
    simp only [articleHalfRecenteringCandidateAxis, PiLp.add_apply,
      PiLp.smul_apply, sphereChartXAxis, EuclideanSpace.single,
      PiLp.single_apply]
    dsimp [articleHalfRecenteringCandidateSine, d, q]
    field_simp [hd, hq]
    ring
  have hcoord2 :
      (sphereChartInverse (articleHalfRecenteringCandidateAxis m p)).ofLp 2 =
        -(m / q) := by
    rw [sphereChartInverse_second_transverse_coord, hden]
    simp only [articleHalfRecenteringCandidateAxis, PiLp.add_apply,
      PiLp.smul_apply, sphereChartXAxis, EuclideanSpace.single,
      PiLp.single_apply]
    dsimp [articleHalfRecenteringCandidateSine, d, q]
    field_simp [hd, hq]
    ring
  ext i
  fin_cases i
  · simpa using hcoord0
  · simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
      PiLp.single_apply]
    simpa [q] using hcoord1
  · simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
      PiLp.single_apply]
    simpa [q] using hcoord2

/-- The source's origin-shift identity, now composed through the actual
`sphereChartInverse` and the transpose formula for its displayed columns. -/
theorem articleHalfRecenteringQTranspose_chartAxis_inverse (m p : ℝ) :
    sphereChartInverse (articleHalfRecenteringQTranspose m p sphereChartXAxis) =
      (-(m * p / Real.sqrt (1 + p ^ 2))) • EuclideanSpace.single 1 1 +
        (-(m / Real.sqrt (1 + p ^ 2))) • EuclideanSpace.single 2 1 := by
  rw [articleHalfRecenteringQTranspose_chartAxis]
  exact articleHalfRecenteringCandidateAxis_inverse m p

/-- The image of the old chart origin under the actual chart-conjugated
recentring map is the exact shift from the source formula. -/
theorem articleHalfRecenteringMap_zero (m p : ℝ) :
    articleHalfRecenteringMap m p 0 =
      (-(m * p / Real.sqrt (1 + p ^ 2))) • EuclideanSpace.single 1 1 +
        (-(m / Real.sqrt (1 + p ^ 2))) • EuclideanSpace.single 2 1 := by
  simp [articleHalfRecenteringMap, sphereChart_zero,
    articleHalfRecenteringQTranspose_chartAxis_inverse]

/-- The actual chart-conjugated map sends the displaced marked point back to
the origin, as required of a recentering. -/
theorem articleHalfRecenteringMap_markedPoint (m p : ℝ) :
    articleHalfRecenteringMap m p (m • EuclideanSpace.single 2 1) = 0 := by
  change sphereChartInverse
    (articleHalfRecenteringQTranspose m p
      (sphereChart (m • EuclideanSpace.single 2 1))) = 0
  rw [articleHalfRecenteringSphereChart_markedPoint]
  rw [(articleHalfRecenteringQTranspose_inverse_on_columns m p).1]
  simp [sphereChartInverse, sphereChartInverseNumerator, sphereChartXAxis]


/-- The derivative of the explicit inverse sphere chart at its marked axis
is the identity, derived by differentiating its actual local inverse law. -/
theorem sphereChartInverse_fderiv_XAxis :
    fderiv ℝ sphereChartInverse sphereChartXAxis =
      ContinuousLinearMap.id ℝ ExteriorAmbient := by
  have hnotSouth : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
    intro h
    have hcoord := congrArg (fun X : ExteriorAmbient => X.ofLp 0) h
    norm_num [sphereChartXAxis] at hcoord
  have hInvSmooth := sphereChartInverse_contDiffAt_of_not_southPole
    sphereChartXAxis hnotSouth
  have hInvDiff : DifferentiableAt ℝ sphereChartInverse sphereChartXAxis :=
    hInvSmooth.differentiableAt (by simp)
  have hInv := hInvDiff.hasFDerivAt
  have hChartSmooth : ContDiffAt ℝ ⊤ sphereChart 0 := by
    apply sphereChart_contDiffAt_of_denom_ne
    simp [sphereChartDenom]
  have hChartDiff : DifferentiableAt ℝ sphereChart 0 :=
    hChartSmooth.differentiableAt (by simp)
  have hChart := hChartDiff.hasFDerivAt
  rw [sphereChart_fderiv_zero] at hChart
  have hInvAt : HasFDerivAt sphereChartInverse
      (fderiv ℝ sphereChartInverse sphereChartXAxis) (sphereChart 0) := by
    simpa using hInv
  have hcomp := hInvAt.comp 0 hChart
  have hEq : (sphereChartInverse ∘ sphereChart) =ᶠ[𝓝 (0 : ExteriorAmbient)]
      id := by
    filter_upwards [Metric.ball_mem_nhds (0 : ExteriorAmbient)
      (by norm_num : (0 : ℝ) < 1)] with Y hY
    have hYnorm : ‖Y‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hY
    exact sphereChartInverse_leftInverse Y hYnorm
  have hidentity := hcomp.congr_of_eventuallyEq hEq.symm
  have hderiv := hidentity.unique (hasFDerivAt_id (0 : ExteriorAmbient))
  simpa using hderiv

/-- Chain rule for the actual recentering map at its marked point: the inverse
chart contributes the identity differential, while the middle map is the
verified frame transpose. -/
theorem articleHalfRecenteringMap_fderiv_markedPoint (m p : ℝ) :
    fderiv ℝ (articleHalfRecenteringMap m p)
        (m • EuclideanSpace.single 2 1) =
      (articleHalfRecenteringQTransposeLinearIsometry m p).toContinuousLinearMap.comp
        (fderiv ℝ sphereChart (m • EuclideanSpace.single 2 1)) := by
  let P : ExteriorAmbient := m • EuclideanSpace.single 2 1
  have hden : sphereChartDenom P ≠ 0 := by
    apply ne_of_gt
    simp [P, sphereChartDenom]
    positivity
  have hChartSmooth : ContDiffAt ℝ ⊤ sphereChart P :=
    sphereChart_contDiffAt_of_denom_ne P hden
  have hChartDiff : DifferentiableAt ℝ sphereChart P :=
    hChartSmooth.differentiableAt (by simp)
  have hChart := hChartDiff.hasFDerivAt
  have hTranspose :=
    (articleHalfRecenteringQTransposeLinearIsometry m p).toContinuousLinearMap.hasFDerivAt
      (x := sphereChart P)
  have hmiddle := hTranspose.comp P hChart
  have hmiddleValue : articleHalfRecenteringQTranspose m p (sphereChart P) =
      sphereChartXAxis := by
    simp only [P, articleHalfRecenteringSphereChart_markedPoint]
    exact (articleHalfRecenteringQTranspose_inverse_on_columns m p).1
  have hnotSouth : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
    intro h
    have hcoord := congrArg (fun X : ExteriorAmbient => X.ofLp 0) h
    norm_num [sphereChartXAxis] at hcoord
  have hInvSmooth := sphereChartInverse_contDiffAt_of_not_southPole
    sphereChartXAxis hnotSouth
  have hInvDiff : DifferentiableAt ℝ sphereChartInverse sphereChartXAxis :=
    hInvSmooth.differentiableAt (by simp)
  have hInv := hInvDiff.hasFDerivAt
  rw [sphereChartInverse_fderiv_XAxis] at hInv
  have hInvAt : HasFDerivAt sphereChartInverse
      (ContinuousLinearMap.id ℝ ExteriorAmbient)
      (articleHalfRecenteringQTranspose m p (sphereChart P)) := by
    simpa [hmiddleValue] using hInv
  have hmap : HasFDerivAt (articleHalfRecenteringMap m p)
      ((articleHalfRecenteringQTransposeLinearIsometry m p).toContinuousLinearMap.comp
        (fderiv ℝ sphereChart P)) P := by
    change HasFDerivAt
      (fun X => sphereChartInverse
        (articleHalfRecenteringQTranspose m p (sphereChart X)))
      ((articleHalfRecenteringQTransposeLinearIsometry m p).toContinuousLinearMap.comp
        (fderiv ℝ sphereChart P)) P
    exact hInvAt.comp P hmiddle
  have hmapDiff : DifferentiableAt ℝ (articleHalfRecenteringMap m p) P :=
    hmap.differentiableAt
  have hcanonical := hmapDiff.hasFDerivAt
  have heq := hcanonical.unique hmap
  simpa using heq

/-- The derivative of the sphere chart sends the graph's horizontal tangent
direction at `(0,0,m)` to the first displayed frame column, up to its exact
conformal scale. -/
theorem sphereChart_fderiv_markedPoint_first (m : ℝ) :
    fderiv ℝ sphereChart (m • EuclideanSpace.single 2 1)
        (EuclideanSpace.single 0 1) =
      (1 / (1 + m ^ 2 / 4)) • articleHalfRecenteringQColumn0 m := by
  let P : ExteriorAmbient := m • EuclideanSpace.single 2 1
  have hP0 : P.ofLp 0 = 0 := by simp [P]
  have hP1 : P.ofLp 1 = 0 := by simp [P]
  have hP2 : P.ofLp 2 = m := by simp [P]
  have hnorm : ‖P‖ ^ 2 = m ^ 2 := by
    rw [sphereChart_norm_sq_coords, hP0, hP1, hP2]
    simp
  have hden : sphereChartDenom P = 1 + m ^ 2 / 4 := by
    simp [sphereChartDenom, hP0, hnorm]
  have hdenpos : 0 < 1 + m ^ 2 / 4 := by positivity
  have hinner : inner ℝ P (EuclideanSpace.single 0 1) = 0 := by
    rw [PiLp.inner_apply]
    simp [P, EuclideanSpace.single, PiLp.single_apply]
  rw [sphereChart_fderiv P (ne_of_gt (by rw [hden]; exact hdenpos)),
    sphereChartDerivative_apply, hden]
  ext i
  fin_cases i
  · simp [sphereChartNumerator, sphereChartXAxis, P, hP0, hnorm, hinner,
      articleHalfRecenteringQColumn0, articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine, EuclideanSpace.single]
    field_simp [ne_of_gt hdenpos]
    ring_nf
  · simp [sphereChartNumerator, sphereChartXAxis, P,
      hnorm, hinner, articleHalfRecenteringQColumn0, EuclideanSpace.single]
  · simp [sphereChartNumerator, sphereChartXAxis, P, hP2, hnorm, hinner,
      articleHalfRecenteringQColumn0, articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine, EuclideanSpace.single]
    field_simp [ne_of_gt hdenpos]

/-- The other graph tangent direction is sent by the sphere chart to the
second frame column, with its exact scale depending on the tangent slope. -/
theorem sphereChart_fderiv_markedPoint_tangent (m p : ℝ) :
    fderiv ℝ sphereChart (m • EuclideanSpace.single 2 1)
        (EuclideanSpace.single 1 1 + p • EuclideanSpace.single 2 1) =
      (Real.sqrt (1 + p ^ 2) / (1 + m ^ 2 / 4)) •
        articleHalfRecenteringQColumn1 m p := by
  let P : ExteriorAmbient := m • EuclideanSpace.single 2 1
  let V : ExteriorAmbient := EuclideanSpace.single 1 1 +
    p • EuclideanSpace.single 2 1
  have hP0 : P.ofLp 0 = 0 := by simp [P]
  have hP1 : P.ofLp 1 = 0 := by simp [P]
  have hP2 : P.ofLp 2 = m := by simp [P]
  have hnorm : ‖P‖ ^ 2 = m ^ 2 := by
    rw [sphereChart_norm_sq_coords, hP0, hP1, hP2]
    simp
  have hden : sphereChartDenom P = 1 + m ^ 2 / 4 := by
    simp [sphereChartDenom, hP0, hnorm]
  have hdenpos : 0 < 1 + m ^ 2 / 4 := by positivity
  have hV0 : V.ofLp 0 = 0 := by simp [V]
  have hinner : inner ℝ P V = m * p := by
    rw [PiLp.inner_apply]
    simp [P, V, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.single, PiLp.single_apply]
    ring
  have hrootpos : 0 < Real.sqrt (1 + p ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg p])
  have hroot : Real.sqrt (1 + p ^ 2) ≠ 0 := hrootpos.ne'
  have hroot2 : Real.sqrt (1 + p ^ 2) ^ 2 = 1 + p ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg p])
  rw [sphereChart_fderiv P (ne_of_gt (by rw [hden]; exact hdenpos)),
    sphereChartDerivative_apply, hden]
  ext i
  fin_cases i
  · simp [sphereChartNumerator, sphereChartXAxis, P, V, hP0,
      hnorm, hV0, hinner, articleHalfRecenteringQColumn1,
      articleHalfRecenteringQMeridian, articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine, EuclideanSpace.single]
    field_simp [ne_of_gt hdenpos, hroot]
    ring_nf
  · simp [sphereChartNumerator, sphereChartXAxis, P, V, hP1,
      hnorm, hV0, hinner, articleHalfRecenteringQColumn1,
      articleHalfRecenteringQMeridian, EuclideanSpace.single]
    field_simp [ne_of_gt hdenpos, hroot]
  · simp [sphereChartNumerator, sphereChartXAxis, P, V, hP2,
      hnorm, hV0, hinner, articleHalfRecenteringQColumn1,
      articleHalfRecenteringQMeridian, articleHalfRecenteringCandidateFirst,
      articleHalfRecenteringCandidateSine, EuclideanSpace.single]
    field_simp [ne_of_gt hdenpos, hroot]
    ring_nf

/-- The actual recentering differential sends the two tangent directions of
the half-centre graph to the two horizontal coordinate axes. This proves the
source's tangent-plane normalization at the marked point. -/
theorem articleHalfRecenteringMap_fderiv_markedPoint_horizontal (m p : ℝ) :
    fderiv ℝ (articleHalfRecenteringMap m p)
        (m • EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1) =
      (1 / (1 + m ^ 2 / 4)) • EuclideanSpace.single 0 1 ∧
    fderiv ℝ (articleHalfRecenteringMap m p)
        (m • EuclideanSpace.single 2 1)
        (EuclideanSpace.single 1 1 + p • EuclideanSpace.single 2 1) =
      (Real.sqrt (1 + p ^ 2) / (1 + m ^ 2 / 4)) •
        EuclideanSpace.single 1 1 := by
  have hcol0 :
      (articleHalfRecenteringQTransposeLinearIsometry m p).toContinuousLinearMap
        (articleHalfRecenteringQColumn0 m) = EuclideanSpace.single 0 1 := by
    change articleHalfRecenteringQTranspose m p
      (articleHalfRecenteringQColumn0 m) = EuclideanSpace.single 0 1
    exact (articleHalfRecenteringQTranspose_inverse_on_columns m p).1
  have hcol1 :
      (articleHalfRecenteringQTransposeLinearIsometry m p).toContinuousLinearMap
        (articleHalfRecenteringQColumn1 m p) = EuclideanSpace.single 1 1 := by
    change articleHalfRecenteringQTranspose m p
      (articleHalfRecenteringQColumn1 m p) = EuclideanSpace.single 1 1
    exact (articleHalfRecenteringQTranspose_inverse_on_columns m p).2.1
  constructor
  · rw [articleHalfRecenteringMap_fderiv_markedPoint,
      ContinuousLinearMap.comp_apply, sphereChart_fderiv_markedPoint_first,
      map_smul, hcol0]
  · rw [articleHalfRecenteringMap_fderiv_markedPoint,
      ContinuousLinearMap.comp_apply, sphereChart_fderiv_markedPoint_tangent,
      map_smul, hcol1]


/-- Smoothness at the actual displaced point used for recentering. The
intermediate image there is the chart axis, safely away from the inverse
chart's excluded south pole. -/
theorem articleHalfRecenteringMap_contDiffAt_markedPoint (m p : ℝ) :
    ContDiffAt ℝ ⊤ (articleHalfRecenteringMap m p)
      (m • EuclideanSpace.single 2 1) := by
  have hden : sphereChartDenom (m • EuclideanSpace.single 2 1 : ExteriorAmbient) ≠ 0 := by
    apply ne_of_gt
    simp [sphereChartDenom]
    positivity
  have hXi : ContDiffAt ℝ ⊤ sphereChart (m • EuclideanSpace.single 2 1) :=
    sphereChart_contDiffAt_of_denom_ne _ hden
  have hLin : ContDiffAt ℝ ⊤
      (articleHalfRecenteringQTranspose m p)
      (sphereChart (m • EuclideanSpace.single 2 1)) := by
    change ContDiffAt ℝ ⊤
      (articleHalfRecenteringQTransposeLinearIsometry m p)
      (sphereChart (m • EuclideanSpace.single 2 1))
    exact (articleHalfRecenteringQTransposeLinearIsometry m p).contDiff.contDiffAt
  have hmiddle : ContDiffAt ℝ ⊤
      (fun X => articleHalfRecenteringQTranspose m p (sphereChart X))
      (m • EuclideanSpace.single 2 1) :=
    hLin.comp _ hXi
  have hmiddleValue :
      articleHalfRecenteringQTranspose m p
        (sphereChart (m • EuclideanSpace.single 2 1)) = sphereChartXAxis := by
    rw [articleHalfRecenteringSphereChart_markedPoint]
    exact (articleHalfRecenteringQTranspose_inverse_on_columns m p).1
  have hnotSouth : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
    intro h
    have hcoord := congrArg (fun X : ExteriorAmbient => X.ofLp 0) h
    norm_num [sphereChartXAxis] at hcoord
  have hInv := sphereChartInverse_contDiffAt_of_not_southPole
    sphereChartXAxis hnotSouth
  unfold articleHalfRecenteringMap
  exact hInv.comp_contDiffWithinAt_of_eq _ hmiddle hmiddleValue


end SteklovLean.Realization.Finite


