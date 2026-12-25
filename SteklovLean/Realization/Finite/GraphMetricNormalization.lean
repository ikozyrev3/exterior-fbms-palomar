module

public import SteklovLean.Realization.Finite.IntrinsicOrientedNormal
public import SteklovLean.Realization.Finite.ScalarContractionFrames
public import SteklovLean.Realization.Finite.SourceGraphCoordinateParameter

@[expose] public section

/-! Explicit orthonormalization of the ACTUAL graph Gram metric. The
coordinate change and its inverse are constructed, never supplied as data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

def graphFirstTangentScale (D : ℂ →L[ℝ] ℝ) : ℝ := Real.sqrt (1+(D 1)^2)

theorem graphFirstTangentScale_pos (D : ℂ →L[ℝ] ℝ) : 0 < graphFirstTangentScale D := by
  unfold graphFirstTangentScale
  exact Real.sqrt_pos.2 (by positivity)

theorem graphFirstTangentScale_sq (D : ℂ →L[ℝ] ℝ) :
    graphFirstTangentScale D ^ 2 = 1+(D 1)^2 :=
  Real.sq_sqrt (by positivity)

theorem complexLinearMap_coordinate_value (D : ℂ →L[ℝ] ℝ) (z : ℂ) :
    D z = z.re * D 1 + z.im * D Complex.I := by
  have he : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [he]
  simp only [map_add,map_smul,smul_eq_mul]

theorem complex_real_inner_cartesian (v w : ℂ) :
    inner ℝ v w = v.re*w.re+v.im*w.im := by
  change (w * star v).re = _
  simp [Complex.mul_re]
  <;> ring

/-- Explicit triangular normalization of the original graph coordinates,
with a PROVED inverse on the entire original planar parameter vector space. -/
def graphMetricNormalizingEquiv (D : ℂ →L[ℝ] ℝ) : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := ⟨z.re / graphFirstTangentScale D -
    z.im * D 1 * D Complex.I / (graphFirstTangentScale D * ‖heightGraphNormal D‖),
    z.im * graphFirstTangentScale D / ‖heightGraphNormal D‖⟩
  invFun z := ⟨graphFirstTangentScale D * z.re + z.im * D 1 * D Complex.I / graphFirstTangentScale D,
    z.im * ‖heightGraphNormal D‖ / graphFirstTangentScale D⟩
  map_add' := by intro z w; apply Complex.ext <;> simp <;> ring
  map_smul' := by intro r z; apply Complex.ext <;> simp <;> ring
  left_inv := by
    intro z
    have hs := (graphFirstTangentScale_pos D).ne'
    have hW := norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D)
    apply Complex.ext <;> dsimp <;> field_simp [hs,hW] <;> ring
  right_inv := by
    intro z
    have hs := (graphFirstTangentScale_pos D).ne'
    have hW := norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D)
    apply Complex.ext <;> dsimp <;> field_simp [hs,hW] <;> ring

theorem graphMetricNormalizingEquiv_one (D : ℂ →L[ℝ] ℝ) :
    graphMetricNormalizingEquiv D 1 = (graphFirstTangentScale D)⁻¹ • (1 : ℂ) := by
  have hs := (graphFirstTangentScale_pos D).ne'
  apply Complex.ext <;> simp [graphMetricNormalizingEquiv, div_eq_mul_inv] <;> field_simp [hs] <;> ring

theorem graphMetricNormalizingEquiv_I (D : ℂ →L[ℝ] ℝ) :
    graphMetricNormalizingEquiv D Complex.I =
      ((-D 1 * D Complex.I / (graphFirstTangentScale D * ‖heightGraphNormal D‖)) : ℝ) • (1 : ℂ) +
        ((graphFirstTangentScale D / ‖heightGraphNormal D‖) : ℝ) • Complex.I := by
  apply Complex.ext <;> simp [graphMetricNormalizingEquiv, neg_div] <;>
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_im]

theorem graphMetricNormalizingEquiv_height_one (D : ℂ →L[ℝ] ℝ) :
    D (graphMetricNormalizingEquiv D 1) = D 1 / graphFirstTangentScale D := by
  rw [graphMetricNormalizingEquiv_one,map_smul]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem graphMetricNormalizingEquiv_height_I (D : ℂ →L[ℝ] ℝ) :
    D (graphMetricNormalizingEquiv D Complex.I) =
      D Complex.I / (graphFirstTangentScale D * ‖heightGraphNormal D‖) := by
  rw [graphMetricNormalizingEquiv_I,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  have hs := (graphFirstTangentScale_pos D).ne'
  have hW := norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D)
  have hsq := graphFirstTangentScale_sq D
  field_simp [hs,hW]
  rw [hsq]
  ring


/-- The true graph derivatives of the normalized original coordinate
vectors are orthonormal in actual Euclidean ambient three-space. -/
theorem graphMetricNormalizingEquiv_orthonormal (D : ℂ →L[ℝ] ℝ) :
    Orthonormal ℝ (fun i : Fin 2 ↦ heightGraphDifferential D
      (graphMetricNormalizingEquiv D (Complex.orthonormalBasisOneI i))) := by
  have hs := (graphFirstTangentScale_pos D).ne'
  have hW := norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D)
  have hsq := graphFirstTangentScale_sq D
  have hWsq := heightGraphNormal_norm_sq D
  have h00 : inner ℝ (heightGraphDifferential D (graphMetricNormalizingEquiv D 1))
      (heightGraphDifferential D (graphMetricNormalizingEquiv D 1)) = 1 := by
    rw [heightGraphDifferential_inner, complex_real_inner_cartesian]
    simp only [graphMetricNormalizingEquiv_height_one]
    simp [graphMetricNormalizingEquiv]
    field_simp [hs,hW]
    nlinarith [hsq]
  have h01 : inner ℝ (heightGraphDifferential D (graphMetricNormalizingEquiv D 1))
      (heightGraphDifferential D (graphMetricNormalizingEquiv D Complex.I)) = 0 := by
    rw [heightGraphDifferential_inner, complex_real_inner_cartesian]
    simp only [graphMetricNormalizingEquiv_height_one,graphMetricNormalizingEquiv_height_I]
    simp [graphMetricNormalizingEquiv]
    <;> field_simp [hs,hW]
    <;> ring
  have h11 : inner ℝ (heightGraphDifferential D (graphMetricNormalizingEquiv D Complex.I))
      (heightGraphDifferential D (graphMetricNormalizingEquiv D Complex.I)) = 1 := by
    rw [heightGraphDifferential_inner, complex_real_inner_cartesian]
    simp only [graphMetricNormalizingEquiv_height_I]
    simp [graphMetricNormalizingEquiv]
    field_simp [hs,hW]
    linear_combination (graphFirstTangentScale D ^ 2-(D Complex.I)^2)*hsq -
      graphFirstTangentScale D ^ 2*hWsq
  apply orthonormal_iff_ite.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using h00
  · simpa using h01
  · simpa using (real_inner_comm
        (heightGraphDifferential D (graphMetricNormalizingEquiv D 1))
        (heightGraphDifferential D (graphMetricNormalizingEquiv D Complex.I))).trans h01
  · simpa using h11


/-- The normalized actual graph differential is a genuine linear isometry
of the original planar vector space into actual Euclidean three-space. -/
def graphNormalizedDifferential (D : ℂ →L[ℝ] ℝ) : ℂ →ₗᵢ[ℝ] ExteriorAmbient :=
  ((heightGraphDifferential D).toLinearMap.comp (graphMetricNormalizingEquiv D).toLinearMap).isometryOfOrthonormal
    (v := Complex.orthonormalBasisOneI.toBasis) Complex.orthonormalBasisOneI.orthonormal
    (by simpa only [Function.comp_def,LinearMap.comp_apply,OrthonormalBasis.coe_toBasis] using!
      graphMetricNormalizingEquiv_orthonormal D)

/-- Full actual metric normalization, for EVERY original parameter vector. -/
theorem graphMetricNormalizingEquiv_inner (D : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    inner ℝ (graphMetricNormalizingEquiv D v) (graphMetricNormalizingEquiv D w) +
      D (graphMetricNormalizingEquiv D v) * D (graphMetricNormalizingEquiv D w) = inner ℝ v w := by
  have hh := (graphNormalizedDifferential D).inner_map_map v w
  change inner ℝ (heightGraphDifferential D (graphMetricNormalizingEquiv D v))
    (heightGraphDifferential D (graphMetricNormalizingEquiv D w)) = _ at hh
  rw [heightGraphDifferential_inner] at hh
  exact hh

/-- The contraction of ANY actual bilinear form on the normalized graph
coordinates equals the contraction with the TRUE inverse Gram matrix.
No symmetry or desired curvature value is an input. -/
theorem graphNormalizing_bilinear_trace
    {T : Type*} [AddCommGroup T] [Module ℝ T]
    (D : ℂ →L[ℝ] ℝ) (L : ℂ →ₗ[ℝ] T) (B : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) :
    B (L (graphMetricNormalizingEquiv D 1)) (L (graphMetricNormalizingEquiv D 1)) +
      B (L (graphMetricNormalizingEquiv D Complex.I)) (L (graphMetricNormalizingEquiv D Complex.I)) =
      ∑ i : Fin 2, ∑ j : Fin 2, (heightGraphMetricMatrix D)⁻¹ i j *
        B (L (complexCartesianVector i)) (L (complexCartesianVector j)) := by
  have hs := (graphFirstTangentScale_pos D).ne'
  have hW := norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D)
  have hsq := graphFirstTangentScale_sq D
  have hWsq := heightGraphNormal_norm_sq D
  rw [graphMetricNormalizingEquiv_one,graphMetricNormalizingEquiv_I]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    Fin.sum_univ_two,heightGraphMetricMatrix_inv]
  simp [complexCartesianVector]
  rw [← heightGraphNormal_norm_sq]
  field_simp [hs,hW]
  linear_combination (B (L 1) (L 1))*hWsq +
    (graphFirstTangentScale D^2 * B (L Complex.I) (L Complex.I) -
      (1+(D Complex.I)^2)*B (L 1) (L 1))*hsq


/-- Transfer the CONSTRUCTED graph normalization to any actual tangent
space with its PROVED graph Gram metric. The coordinate equivalence and
metric are inputs; neither an orthonormal frame nor an isometry is. -/
def graphMetricSourceIsometry
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (D : ℂ →L[ℝ] ℝ) (L : ℂ ≃ₗ[ℝ] T)
    (hmetric : ∀ v w : ℂ, inner ℝ (L v) (L w) = inner ℝ v w + D v * D w) : ℂ ≃ₗᵢ[ℝ] T :=
  LinearEquiv.isometryOfInner ((graphMetricNormalizingEquiv D).trans L) (by
    intro v w
    change inner ℝ (L (graphMetricNormalizingEquiv D v)) (L (graphMetricNormalizingEquiv D w)) = _
    rw [hmetric]
    exact graphMetricNormalizingEquiv_inner D v w)

def graphMetricSourceOrthonormalBasis
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (D : ℂ →L[ℝ] ℝ) (L : ℂ ≃ₗ[ℝ] T)
    (hmetric : ∀ v w : ℂ, inner ℝ (L v) (L w) = inner ℝ v w + D v * D w) :
    OrthonormalBasis (Fin 2) ℝ T :=
  Complex.orthonormalBasisOneI.map (graphMetricSourceIsometry D L hmetric)

theorem graphMetricSourceOrthonormalBasis_apply
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (D : ℂ →L[ℝ] ℝ) (L : ℂ ≃ₗ[ℝ] T)
    (hmetric : ∀ v w : ℂ, inner ℝ (L v) (L w) = inner ℝ v w + D v * D w) (i : Fin 2) :
    graphMetricSourceOrthonormalBasis D L hmetric i =
      L (graphMetricNormalizingEquiv D (Complex.orthonormalBasisOneI i)) := rfl

/-- Intrinsic contraction in the CONSTRUCTED actual orthonormal basis
is the inverse-Gram contraction of the original coordinate coefficients. -/
theorem graphMetricSourceOrthonormalBasis_trace
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (D : ℂ →L[ℝ] ℝ) (L : ℂ ≃ₗ[ℝ] T)
    (hmetric : ∀ v w : ℂ, inner ℝ (L v) (L w) = inner ℝ v w + D v * D w)
    (B : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) :
    ∑ i : Fin 2, B (graphMetricSourceOrthonormalBasis D L hmetric i)
      (graphMetricSourceOrthonormalBasis D L hmetric i) =
      ∑ i : Fin 2, ∑ j : Fin 2, (heightGraphMetricMatrix D)⁻¹ i j *
        B (L (complexCartesianVector i)) (L (complexCartesianVector j)) := by
  have he : (∑ i : Fin 2, B (graphMetricSourceOrthonormalBasis D L hmetric i)
      (graphMetricSourceOrthonormalBasis D L hmetric i)) =
      B (L (graphMetricNormalizingEquiv D 1)) (L (graphMetricNormalizingEquiv D 1)) +
        B (L (graphMetricNormalizingEquiv D Complex.I)) (L (graphMetricNormalizingEquiv D Complex.I)) := by
    simp [Fin.sum_univ_two,graphMetricSourceOrthonormalBasis_apply]
  rw [he]
  exact graphNormalizing_bilinear_trace D L.toLinearMap B


/-- A pointwise ambient normal expression on the source, whose restriction
to the ORIGINAL graph region is the genuine physical graph normal. -/
def RegularGraphEndPresentation.sourceGraphNormal
    {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}
    (G : RegularGraphEndPresentation X) (p : M) : ExteriorAmbient :=
  G.physicalGraphUnitNormal (G.horizontal p)

theorem RegularGraphEndPresentation.sourceGraphNormal_at
    {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}
    (G : RegularGraphEndPresentation X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    G.sourceGraphNormal (G.parameter z : M) = G.physicalGraphUnitNormal z.1 := by
  rw [RegularGraphEndPresentation.sourceGraphNormal,G.horizontal_parameter]

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Original article scalar A on the actual original coordinate vectors
is the ACTUAL original height second form, with the article argument order. -/
theorem RegularGraphEndPresentation.articleScalarA_coordinate_coefficients
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) (i j : Fin 2) :
    articleScalarA F G.sourceGraphNormal (G.parameter z : M)
      (fderiv ℝ (G.sourceCoordinateParameter (I := 𝓡∂ 2) z) z.1 (complexCartesianVector i))
      (fderiv ℝ (G.sourceCoordinateParameter (I := 𝓡∂ 2) z) z.1 (complexCartesianVector j)) =
      heightGraphSecondFormMatrix G.height z.1 i j := by
  simp only [articleScalarA,
    HigherCodimensionImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalForm_apply,
    HigherCodimensionImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalFormNormalRaw_coe]
  rw [G.sourceGraphNormal_at,real_inner_comm]
  rw [G.sourceSecondForm_height_coefficient F z (complexCartesianVector j) (complexCartesianVector i),
    heightHessian_slice_eq (isOpen_complexExterior G.radius) G.height_smooth z.2]
  exact (heightGraphSecondFormMatrix_eq (isOpen_complexExterior G.radius) G.height_smooth z.2 i j).symm

/-- FULL original scalar sum-trace identification. The source induced
orthonormal basis is CONSTRUCTED from its proved coordinate metric and
bijective tangent map; no frame, trace equality or curvature conclusion is
an input. -/
theorem RegularGraphEndPresentation.articleScalarH_eq_graph_trace
    (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    articleScalarH F G.sourceGraphNormal (G.parameter z : M) =
      heightGraphMeanCurvatureTrace G.height z.1 := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
  let L : ℂ ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) (G.parameter z : M) :=
    LinearEquiv.ofBijective (fderiv ℝ (G.sourceCoordinateParameter (I := 𝓡∂ 2) z) z.1).toLinearMap
      (G.sourceCoordinateParameter_fderiv_bijective F z)
  have hm : ∀ v w : ℂ, inner ℝ (L v) (L w) =
      inner ℝ v w + fderiv ℝ G.height z.1 v * fderiv ℝ G.height z.1 w := by
    intro v w
    change pullbackInner F (G.parameter z : M)
      (fderiv ℝ (G.sourceCoordinateParameter (I := 𝓡∂ 2) z) z.1 v)
      (fderiv ℝ (G.sourceCoordinateParameter (I := 𝓡∂ 2) z) z.1 w) = _
    exact G.pullbackInner_coordinate_vectors F z v w
  let b := graphMetricSourceOrthonormalBasis (fderiv ℝ G.height z.1) L hm
  have ht := graphMetricSourceOrthonormalBasis_trace (fderiv ℝ G.height z.1) L hm
    (articleScalarBilinear F G.sourceGraphNormal (G.parameter z : M)).toBilinForm
  rw [articleScalarH_eq_in_any_frame F G.sourceGraphNormal (G.parameter z : M) b]
  change (∑ i : Fin 2, articleScalarA F G.sourceGraphNormal (G.parameter z : M) (b i) (b i)) = _
  have ht' : (∑ i : Fin 2, articleScalarA F G.sourceGraphNormal (G.parameter z : M) (b i) (b i)) =
      ∑ i : Fin 2, ∑ j : Fin 2, (heightGraphMetricMatrix (fderiv ℝ G.height z.1))⁻¹ i j *
        articleScalarA F G.sourceGraphNormal (G.parameter z : M)
          (L (complexCartesianVector i)) (L (complexCartesianVector j)) := by
    simpa only [ContinuousLinearMap.toBilinForm_apply,articleScalarBilinear_apply] using ht
  rw [ht']
  unfold heightGraphMeanCurvatureTrace
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact G.articleScalarA_coordinate_coefficients F z i j

/-- Actual original minimality now forces the true graph trace to vanish. -/
theorem ArticleExteriorMinimalSurface.graph_trace_zero
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    heightGraphMeanCurvatureTrace G.height z.1 = 0 := by
  rw [← G.articleScalarH_eq_graph_trace F z]
  exact S.geometry.scalarH_zero G.sourceGraphNormal (G.parameter z : M)


end SteklovLean.Realization.Finite


