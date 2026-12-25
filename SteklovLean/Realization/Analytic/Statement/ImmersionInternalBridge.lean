module

public import SteklovLean.ImmersionMinimalCoordinates
public import SteklovLean.ImmersionSecondFundamentalFormSymmetry
public import SteklovLean.MinimalCoordinateTraceBasisIndependent
public import SteklovLean.Realization.Analytic.Statement.ImmersionDifferential

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.CovariantHessian
end SteklovLean.CovariantHessian
namespace SteklovLean.ImmersionCoordinateHessian
end SteklovLean.ImmersionCoordinateHessian
namespace SteklovLean.ImmersionLeviCivita
end SteklovLean.ImmersionLeviCivita

@[expose] public section

open scoped ContDiff ContMDiff Manifold RealInnerProductSpace
open Bundle

noncomputable section

namespace RealizationChallenge

open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionCoordinateHessian
open SteklovLean.CovariantHessian
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionMinimalCoordinates
open SteklovLean.MinimalCoordinateTrace
open SteklovLean.MinimalCoordinateTraceBasisIndependent
open SteklovLean.ImmersionDifferentialInjective
open SteklovLean.ImmersionGaussFormula
open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPointwiseSecondFundamentalForm
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionSecondFundamentalFormSymmetry

/-- Convert the standalone statement's genuine immersion into the library's existing
`C2Immersion`. The source manifold, half-space model, and ambient Euclidean three-space are
definitionally the same on both sides; this adapter does not add geometric data. -/
def SurfaceImmersion.toC2Immersion {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) :
    C2Immersion (M := M) SurfaceModel :=
  ⟨X.toFun, Manifold.IsImmersionOfComplement.isImmersion (F := X.isImmersion.complement) fun x =>
    let k := X.isImmersion.isImmersionOfComplement_complement x
    Manifold.IsImmersionAtOfComplement.mk_of_charts k.equiv k.domChart k.codChart k.mem_domChart_source k.mem_codChart_source
      (IsManifold.maximalAtlas_subset_of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞) k.domChart_mem_maximalAtlas)
      (IsManifold.maximalAtlas_subset_of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞) k.codChart_mem_maximalAtlas)
      k.source_subset_preimage_source k.writtenInCharts⟩

@[simp]
theorem SurfaceImmersion.toC2Immersion_toFun {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) :
    X.toC2Immersion.toFun = X.toFun :=
  rfl


/-- The standalone chart tangent image is exactly the internal immersion tangent image. The
inverse-chart differential is surjective, so the factorization of `chartDifferential` does not
shrink the range of the actual manifold differential. -/
theorem SurfaceImmersion.chartTangentImage_eq_tangentImage {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M) (p : M) :
    chartTangentImage X p = tangentImage X.toC2Immersion p := by
  let F := X.toC2Immersion
  have hfactor : chartDifferential X p =
      (ambientDifferential F p).comp
        (mfderivWithin (I := 𝓘(ℝ, Plane)) (I' := SurfaceModel)
          (extChartAt SurfaceModel p).symm (Set.range SurfaceModel)
          (extChartAt SurfaceModel p p)) := by
    simpa [F, SurfaceImmersion.toC2Immersion, ambientDifferential] using
      chartDifferential_eq_mvfderiv_comp_chartSymm X p
  have hle : chartTangentImage X p ≤ tangentImage F p := by
    change LinearMap.range (chartDifferential X p).toLinearMap ≤
      LinearMap.range (ambientDifferential F p).toLinearMap
    rw [hfactor]
    exact LinearMap.range_comp_le_range _ _
  have hChartDim : Module.finrank ℝ (chartTangentImage X p) = 2 := by
    rw [chartTangentImage]
    exact (LinearMap.finrank_range_of_inj
      (f := (chartDifferential X p).toLinearMap) (chartDifferential_injective X p)).trans
      (by norm_num [Plane])
  have hFInj : Function.Injective (ambientDifferential F p) :=
    ambientDifferential_injective F p
  have hPlaneDim : Module.finrank ℝ Plane = 2 := by
    norm_num [Plane]
  have hTangentDim : Module.finrank ℝ (TangentSpace SurfaceModel p) = 2 :=
    (VectorBundle.finrank_eq ℝ Plane (TangentSpace SurfaceModel) p).trans hPlaneDim
  have hFDim : Module.finrank ℝ (tangentImage F p) = 2 := by
    rw [tangentImage]
    exact (LinearMap.finrank_range_of_inj
      (f := (ambientDifferential F p).toLinearMap) hFInj).trans
      hTangentDim
  exact Submodule.eq_of_le_of_finrank_eq hle (hChartDim.trans hFDim.symm)

/-- The ambient representative of the genuine internal pointwise second fundamental form is the
normal component of the standalone within-chart Hessian. This uses the same iterated within
derivative in the fixed extended chart and holds at boundary points as well. -/
theorem SurfaceImmersion.pointwiseSecondFundamentalForm_eq_normalComponent_chartHessian
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) (v w : Plane) :
    (pointwiseSecondFundamentalForm X.toC2Immersion p
        ((tangentModelEquiv (I := SurfaceModel) p).symm v)
        ((tangentModelEquiv (I := SurfaceModel) p).symm w) : Space) =
      normalComponent X.toC2Immersion p (chartHessian X p v w) := by
  let F := X.toC2Immersion
  let V := (tangentModelEquiv (I := SurfaceModel) p).symm v
  let W := (tangentModelEquiv (I := SurfaceModel) p).symm w
  have hraw : (pointwiseSecondFundamentalForm F p V W : Space) =
      normalComponent F p (chartHessian X p v w) := by
    rw [pointwiseSecondFundamentalForm_apply,
      pointwiseSecondFundamentalFormNormalRaw_coe]
    unfold pointwiseSecondFundamentalFormRaw secondFundamentalForm
    rw [ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv]
    simp [V, W, tangentModelEquiv, chartHessian,
      SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart,
      SurfaceImmersion.toC2Immersion, F]
    rfl
  simpa [F, V, W] using hraw

/-- The normal component of the standalone inverse-metric Hessian numerator is the adjugate-metric
contraction formed from the internal pointwise second fundamental form. Its coefficients are the
induced metric entries in the canonical chart basis; no minimality or boundary hypothesis is
assumed. -/
theorem SurfaceImmersion.normalComponent_meanCurvatureNumerator_eq_internalSecondFormContraction
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) :
    let e₁ : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
    let e₂ : Plane := WithLp.toLp 2 ![0, (1 : ℝ)]
    let T := tangentModelEquiv (I := SurfaceModel) p
    normalComponent X.toC2Immersion p (meanCurvatureNumerator X p) =
      (inner ℝ (chartTangent X p e₂) (chartTangent X p e₂)) •
          (pointwiseSecondFundamentalForm X.toC2Immersion p (T.symm e₁) (T.symm e₁) : Space) -
        (inner ℝ (chartTangent X p e₁) (chartTangent X p e₂)) •
          ((pointwiseSecondFundamentalForm X.toC2Immersion p (T.symm e₁) (T.symm e₂) : Space) +
            (pointwiseSecondFundamentalForm X.toC2Immersion p (T.symm e₂) (T.symm e₁) : Space)) +
        (inner ℝ (chartTangent X p e₁) (chartTangent X p e₁)) •
          (pointwiseSecondFundamentalForm X.toC2Immersion p (T.symm e₂) (T.symm e₂) : Space) := by
  let F := X.toC2Immersion
  let e₁ : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₂ : Plane := WithLp.toLp 2 ![0, (1 : ℝ)]
  let T := tangentModelEquiv (I := SurfaceModel) p
  have hproj (a b : Plane) :
      normalComponent F p (chartHessian X p a b) =
        (pointwiseSecondFundamentalForm F p (T.symm a) (T.symm b) : Space) := by
    simpa [F, T] using
      (SurfaceImmersion.pointwiseSecondFundamentalForm_eq_normalComponent_chartHessian
        X p a b).symm
  change normalComponent F p (meanCurvatureNumerator X p) = _
  unfold meanCurvatureNumerator
  simp only [map_sub, map_smul, map_add]
  simp only [chartHessian] at hproj
  rw [hproj e₁ e₁, hproj e₁ e₂, hproj e₂ e₁, hproj e₂ e₂]

/-- In any injective chart differential, the adjugate-metric contraction of a bilinear map is its
Gram determinant times the trace in the Gram--Schmidt orthonormal chart frame. This is the exact
two-dimensional change-of-frame identity needed to compare the article's numerator with the
intrinsic mean-curvature vector. -/
theorem bilinearContraction_eq_gramDet_smul_chartFrameTrace
    (D : Plane →L[ℝ] Space) (hD : Function.Injective D)
    (B : Plane →L[ℝ] Plane →L[ℝ] Space) :
    let e₁ := chartFrameE₁
    let e₂ := chartFrameE₂
    let g₁₁ := inner ℝ (D e₁) (D e₁)
    let g₁₂ := inner ℝ (D e₁) (D e₂)
    let g₂₂ := inner ℝ (D e₂) (D e₂)
    g₂₂ • B e₁ e₁ - g₁₂ • (B e₁ e₂ + B e₂ e₁) + g₁₁ • B e₂ e₂ =
      (g₁₁ * g₂₂ - g₁₂ ^ 2) •
        (B (chartFrameFirst D) (chartFrameFirst D) +
          B (chartFrameSecond D) (chartFrameSecond D)) := by
  dsimp
  let e₁ := chartFrameE₁
  let e₂ := chartFrameE₂
  let α := ‖D e₁‖
  let W := chartFrameW D
  let β := ‖D W‖
  let γ := inner ℝ (D e₁) (D e₂)
  have hα : 0 < α := (chartDifferential_frame_denominators_pos D hD).1
  have hβ : 0 < β := (chartDifferential_frame_denominators_pos D hD).2
  have hnα : ‖D e₁‖ ≠ 0 := ne_of_gt hα
  have hnβ : ‖D W‖ ≠ 0 := ne_of_gt hβ
  have hfirst : chartFrameFirst D = α⁻¹ • e₁ := by
    simp [chartFrameFirst, e₁, α, hnα]
  have hsecond : chartFrameSecond D = β⁻¹ • W := by
    simp [chartFrameSecond, β, W, hnβ]
  have hW : W = e₂ - (γ / α ^ 2) • e₁ := by
    change chartFrameW D = _
    simp [chartFrameW, e₁, e₂, γ, α]
  have hnorm₁ : inner ℝ (D e₁) (D e₁) = α ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
  have hWnorm : β ^ 2 = inner ℝ (D e₂) (D e₂) - γ ^ 2 / α ^ 2 := by
    have hDW : D W = D e₂ - (γ / α ^ 2) • D e₁ := by
      rw [hW]
      simp
    calc
      β ^ 2 = inner ℝ (D W) (D W) := by rw [real_inner_self_eq_norm_sq]
      _ = inner ℝ (D e₂ - (γ / α ^ 2) • D e₁)
            (D e₂ - (γ / α ^ 2) • D e₁) := by rw [hDW]
      _ = inner ℝ (D e₂) (D e₂) - γ ^ 2 / α ^ 2 := by
        simp only [inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, real_inner_comm]
        rw [hnorm₁]
        field_simp [ne_of_gt hα]
        ring
  have hfirstB : B (chartFrameFirst D) (chartFrameFirst D) =
      α⁻¹ ^ 2 • B e₁ e₁ := by
    rw [hfirst]
    simp only [map_smul, smul_apply, smul_smul]
    congr 1
    ring
  have hsecondB : B (chartFrameSecond D) (chartFrameSecond D) =
      β⁻¹ ^ 2 • B W W := by
    rw [hsecond]
    simp only [map_smul, smul_apply, smul_smul]
    congr 1
    ring
  have hWW : B W W = B e₂ e₂ - (γ / α ^ 2) • B e₁ e₂ -
      (γ / α ^ 2) • B e₂ e₁ + (γ / α ^ 2) ^ 2 • B e₁ e₁ := by
    rw [hW]
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_sub, smul_smul, pow_two]
    module
  have hc : inner ℝ (D e₂) (D e₂) = β ^ 2 + γ ^ 2 / α ^ 2 := by
    rw [hWnorm]
    field_simp [ne_of_gt hα]
    ring
  have hcross : inner ℝ (D chartFrameE₁) (D chartFrameE₂) = γ := rfl
  simp only [e₁, e₂] at hnorm₁ hfirstB hsecondB hWW hc hcross ⊢
  rw [hnorm₁, hc, hcross, hfirstB, hsecondB, hWW]
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hdet : α ^ 2 * (β ^ 2 + γ ^ 2 / α ^ 2) - γ ^ 2 =
      α ^ 2 * β ^ 2 := by
    field_simp [hα0]
    ring
  have hA : β ^ 2 + γ ^ 2 / α ^ 2 =
      α ^ 2 * β ^ 2 * α⁻¹ ^ 2 +
        α ^ 2 * β ^ 2 * β⁻¹ ^ 2 * (γ / α ^ 2) ^ 2 := by
    field_simp [hα0, hβ0]
  have hB : γ = α ^ 2 * β ^ 2 * β⁻¹ ^ 2 * (γ / α ^ 2) := by
    field_simp [hα0, hβ0]
  have hC : α ^ 2 = α ^ 2 * β ^ 2 * β⁻¹ ^ 2 := by
    field_simp [hβ0]
  rw [hdet]
  simp only [smul_add, smul_sub, smul_smul]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  linear_combination ((B chartFrameE₁ chartFrameE₁).ofLp k) * hA -
    ((B chartFrameE₁ chartFrameE₂).ofLp k) * hB -
    ((B chartFrameE₂ chartFrameE₁).ofLp k) * hB +
    ((B chartFrameE₂ chartFrameE₂).ofLp k) * hC

/-- The normal projection of the article's inverse-metric Hessian numerator is exactly the Gram
determinant times twice the genuine internal mean-curvature vector. This identity holds at every
point, including the boundary; only the article's minimality predicate itself is restricted to
interior points. -/
theorem SurfaceImmersion.normalComponent_meanCurvatureNumerator_eq_gramDet_smul_two_pointwiseMeanCurvature
    {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [T2Space M]
    [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) :
    let D := chartDifferential X p
    let e₁ := chartFrameE₁
    let e₂ := chartFrameE₂
    let g₁₁ := inner ℝ (D e₁) (D e₁)
    let g₁₂ := inner ℝ (D e₁) (D e₂)
    let g₂₂ := inner ℝ (D e₂) (D e₂)
    normalComponent X.toC2Immersion p (meanCurvatureNumerator X p) =
      (g₁₁ * g₂₂ - g₁₂ ^ 2) •
        ((2 : ℝ) • pointwiseMeanCurvature X.toC2Immersion
          (by norm_num [Plane]) p) := by
  dsimp
  let F := X.toC2Immersion
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace SurfaceModel q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane
      (fun q : M ↦ TangentSpace SurfaceModel q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : FiniteDimensional ℝ (TangentSpace SurfaceModel p) :=
    VectorBundle.finiteDimensional ℝ Plane (TangentSpace SurfaceModel) p
  letI : CompleteSpace (TangentSpace SurfaceModel p) :=
    FiniteDimensional.complete ℝ (TangentSpace SurfaceModel p)
  let T := tangentModelEquiv (I := SurfaceModel) p
  let D := chartDifferential X p
  let L : Plane →L[ℝ] TangentSpace SurfaceModel p := T.symm.toContinuousLinearMap
  let II := ambientPointwiseSecondFundamentalForm F p
  let B : Plane →L[ℝ] Plane →L[ℝ] Space :=
    ContinuousLinearMap.bilinearComp II L L
  have hchart (v : Plane) : D v = ambientDifferential F p (T.symm v) := by
    dsimp [D, F, T]
    rw [chartDifferential_eq_mvfderiv_comp_chartSymm X p]
    simp only [mfderivWithin_range_extChartAt_symm]
    rfl
  have hmetric (v w : Plane) :
      pullbackInner F p (T.symm v) (T.symm w) = inner ℝ (D v) (D w) := by
    rw [pullbackInner_apply, ← hchart v, ← hchart w]
  have hD : Function.Injective D := chartDifferential_injective X p
  let q : Fin 2 → TangentSpace SurfaceModel p :=
    fun i ↦ T.symm (orthonormalChartCoords X p i)
  have hq0 : inner ℝ (q 0) (q 0) = 1 := by
    change pullbackInner F p (T.symm (orthonormalChartCoords X p 0))
      (T.symm (orthonormalChartCoords X p 0)) = 1
    rw [hmetric, real_inner_self_eq_norm_sq,
      chartDifferential_orthonormalChartCoords_first_unit X p hD]
    norm_num
  have hq1 : inner ℝ (q 1) (q 1) = 1 := by
    change pullbackInner F p (T.symm (orthonormalChartCoords X p 1))
      (T.symm (orthonormalChartCoords X p 1)) = 1
    rw [hmetric, real_inner_self_eq_norm_sq,
      chartDifferential_orthonormalChartCoords_second_unit X p hD]
    norm_num
  have hq01 : inner ℝ (q 0) (q 1) = 0 := by
    change pullbackInner F p (T.symm (orthonormalChartCoords X p 0))
      (T.symm (orthonormalChartCoords X p 1)) = 0
    rw [hmetric]
    exact chartDifferential_orthonormalChartCoords_orthogonal X p hD
  have hq10 : inner ℝ (q 1) (q 0) = 0 := by
    rw [real_inner_comm]
    exact hq01
  have hq0norm : ‖q 0‖ = 1 := by
    have hsq : ‖q 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hq0
    nlinarith [norm_nonneg (q 0)]
  have hq1norm : ‖q 1‖ = 1 := by
    have hsq : ‖q 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hq1
    nlinarith [norm_nonneg (q 1)]
  have hq : Orthonormal ℝ q := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hq0norm, hq1norm, hq01, hq10]
  have hE : Module.finrank ℝ Plane = 2 := by norm_num [Plane]
  have hdim : Module.finrank ℝ (TangentSpace SurfaceModel p) = 2 :=
    (VectorBundle.finrank_eq ℝ Plane (TangentSpace SurfaceModel) p).trans hE
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace SurfaceModel p) := by
    rw [Fintype.card_fin, hdim]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace SurfaceModel p) :=
    (basisOfLinearIndependentOfCardEqFinrank hq.linearIndependent hcard).toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact hq)
  have hbcoe : ⇑b = q := by
    simp [b, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  have htrace : traceII b II =
      B (chartFrameFirst D) (chartFrameFirst D) +
        B (chartFrameSecond D) (chartFrameSecond D) := by
    simp [traceII, hbcoe, q, B, L, ContinuousLinearMap.bilinearComp,
      orthonormalChartCoords, D]
  have hmean : meanCurvature b II = pointwiseMeanCurvature F hE p := by
    unfold pointwiseMeanCurvature
    exact meanCurvature_eq_meanCurvature b
      (SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2 SurfaceModel hE p) II
  have htraceMean :
      B (chartFrameFirst D) (chartFrameFirst D) +
        B (chartFrameSecond D) (chartFrameSecond D) =
          (2 : ℝ) • pointwiseMeanCurvature F hE p := by
    calc
      _ = traceII b II := htrace.symm
      _ = (2 : ℝ) • meanCurvature b II :=
        (two_smul_meanCurvature b II).symm
      _ = (2 : ℝ) • pointwiseMeanCurvature F hE p := by rw [hmean]
  let e₁ := chartFrameE₁
  let e₂ := chartFrameE₂
  let g₁₁ := inner ℝ (D e₁) (D e₁)
  let g₁₂ := inner ℝ (D e₁) (D e₂)
  let g₂₂ := inner ℝ (D e₂) (D e₂)
  have hcon := bilinearContraction_eq_gramDet_smul_chartFrameTrace D hD B
  have hnormal :=
    SurfaceImmersion.normalComponent_meanCurvatureNumerator_eq_internalSecondFormContraction X p
  rw [hnormal]
  calc
    _ = (g₁₁ * g₂₂ - g₁₂ ^ 2) •
        (B (chartFrameFirst D) (chartFrameFirst D) +
          B (chartFrameSecond D) (chartFrameSecond D)) := by
      simpa [e₁, e₂, g₁₁, g₁₂, g₂₂, D, F, T, B, L, II,
        chartTangent, chartDifferential, chartFrameE₁, chartFrameE₂,
        ContinuousLinearMap.bilinearComp, ambientPointwiseSecondFundamentalForm_apply,
        pointwiseSecondFundamentalForm_apply, pointwiseSecondFundamentalFormNormalRaw_coe,
        smul_add] using hcon
    _ = (g₁₁ * g₂₂ - g₁₂ ^ 2) •
        ((2 : ℝ) • pointwiseMeanCurvature F hE p) :=
      congrArg (fun z : Space ↦ (g₁₁ * g₂₂ - g₁₂ ^ 2) • z) htraceMean

/-- The determinant of the canonical chart Gram matrix is strictly positive for the differential
of an immersion. The proof factors it as the squared lengths of the two nonzero
Gram--Schmidt directions. -/
theorem chartGramDet_pos_of_injective (D : Plane →L[ℝ] Space)
    (hD : Function.Injective D) :
    0 < inner ℝ (D chartFrameE₁) (D chartFrameE₁) *
        inner ℝ (D chartFrameE₂) (D chartFrameE₂) -
      (inner ℝ (D chartFrameE₁) (D chartFrameE₂)) ^ 2 := by
  let α := ‖D chartFrameE₁‖
  let W := chartFrameW D
  let β := ‖D W‖
  let γ := inner ℝ (D chartFrameE₁) (D chartFrameE₂)
  have hα : 0 < α := (chartDifferential_frame_denominators_pos D hD).1
  have hβ : 0 < β := (chartDifferential_frame_denominators_pos D hD).2
  have hW : W = chartFrameE₂ - (γ / α ^ 2) • chartFrameE₁ := by
    change chartFrameW D = _
    simp [chartFrameW, γ, α]
  have hnorm₁ : inner ℝ (D chartFrameE₁) (D chartFrameE₁) = α ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
  have hWnorm : β ^ 2 =
      inner ℝ (D chartFrameE₂) (D chartFrameE₂) - γ ^ 2 / α ^ 2 := by
    have hDW : D W = D chartFrameE₂ - (γ / α ^ 2) • D chartFrameE₁ := by
      rw [hW]
      simp
    calc
      β ^ 2 = inner ℝ (D W) (D W) := by rw [real_inner_self_eq_norm_sq]
      _ = inner ℝ (D chartFrameE₂ - (γ / α ^ 2) • D chartFrameE₁)
            (D chartFrameE₂ - (γ / α ^ 2) • D chartFrameE₁) := by rw [hDW]
      _ = inner ℝ (D chartFrameE₂) (D chartFrameE₂) - γ ^ 2 / α ^ 2 := by
        simp only [inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, real_inner_comm]
        rw [hnorm₁]
        field_simp [ne_of_gt hα]
        ring
  have hc : inner ℝ (D chartFrameE₂) (D chartFrameE₂) =
      β ^ 2 + γ ^ 2 / α ^ 2 := by
    rw [hWnorm]
    field_simp [ne_of_gt hα]
    ring
  have hdet :
      inner ℝ (D chartFrameE₁) (D chartFrameE₁) *
          inner ℝ (D chartFrameE₂) (D chartFrameE₂) - γ ^ 2 =
        α ^ 2 * β ^ 2 := by
    rw [hnorm₁, hc]
    field_simp [ne_of_gt hα]
    ring
  rw [hdet]
  positivity

/-- At each interior point, the standalone article-shaped minimality condition is equivalent to
vanishing of the genuine internal mean-curvature vector. The determinant factor is nonzero by
immersion injectivity; no boundary assertion is inferred from the article's interior predicate. -/
theorem SurfaceImmersion.normalComponent_meanCurvatureNumerator_eq_zero_iff_pointwiseMeanCurvature_eq_zero
    {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [T2Space M]
    [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) :
    normalComponent X.toC2Immersion p (meanCurvatureNumerator X p) = 0 ↔
      pointwiseMeanCurvature X.toC2Immersion (by norm_num [Plane]) p = 0 := by
  have hdetpos := chartGramDet_pos_of_injective (chartDifferential X p)
    (chartDifferential_injective X p)
  rw [SurfaceImmersion.normalComponent_meanCurvatureNumerator_eq_gramDet_smul_two_pointwiseMeanCurvature]
  let d := inner ℝ (chartDifferential X p chartFrameE₁)
      (chartDifferential X p chartFrameE₁) *
    inner ℝ (chartDifferential X p chartFrameE₂)
      (chartDifferential X p chartFrameE₂) -
    (inner ℝ (chartDifferential X p chartFrameE₁)
      (chartDifferential X p chartFrameE₂)) ^ 2
  have hdpos : 0 < d := by
    exact hdetpos
  have hdne : d * 2 ≠ 0 := mul_ne_zero (ne_of_gt hdpos) (by norm_num)
  constructor
  · intro h
    have hsmul : (d * (2 : ℝ)) •
        pointwiseMeanCurvature X.toC2Immersion (by norm_num [Plane]) p = 0 := by
      simpa [d, smul_smul] using h
    rcases smul_eq_zero.mp hsmul with hzero | hzero
    · exact (hdne hzero).elim
    · exact hzero
  · intro h
    simp [d, h]

/-- The two canonical chart directions span the full chart tangent image. -/
theorem SurfaceImmersion.chartTangentImage_eq_span_chartTangent_standardBasis
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) :
    chartTangentImage X p = Submodule.span ℝ
      {chartTangent X p (WithLp.toLp 2 ![(1 : ℝ), 0]),
       chartTangent X p (WithLp.toLp 2 ![0, (1 : ℝ)])} := by
  let e₁ : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₂ : Plane := WithLp.toLp 2 ![0, (1 : ℝ)]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h0 : e₁ = b 0 := by
    ext i
    fin_cases i <;> simp [e₁, b, EuclideanSpace.basisFun_apply]
  have h1 : e₂ = b 1 := by
    ext i
    fin_cases i <;> simp [e₂, b, EuclideanSpace.basisFun_apply]
  have hspan : Submodule.span ℝ {e₁, e₂} = ⊤ := by
    rw [h0, h1]
    have hset : Set.range b = {b 0, b 1} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · intro hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz | hz
        · exact ⟨0, hz.symm⟩
        · exact ⟨1, hz.symm⟩
    rw [← hset]
    exact b.toBasis.span_eq
  rw [chartTangentImage, LinearMap.range_eq_map, ← hspan, Submodule.map_span]
  apply congrArg (Submodule.span ℝ)
  ext z
  simp [e₁, e₂, chartTangent, chartDifferential,
    Set.mem_insert_iff, Set.mem_singleton_iff]


/-- The standalone projected within-chart Hessian is the genuine normal-valued pointwise second
fundamental form of the same immersion. The chart tangent image is already identified with the
internal tangent plane. This identity holds at boundary points as well. -/
theorem SurfaceImmersion.chartSecondFundamentalNormal_eq_pointwiseSecondFundamentalForm
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) (v w : Plane) :
    chartSecondFundamentalNormal X p v w =
      (pointwiseSecondFundamentalForm X.toC2Immersion p
        ((tangentModelEquiv (I := SurfaceModel) p).symm v)
        ((tangentModelEquiv (I := SurfaceModel) p).symm w) : Space) := by
  let F := X.toC2Immersion
  let V := (tangentModelEquiv (I := SurfaceModel) p).symm v
  let W := (tangentModelEquiv (I := SurfaceModel) p).symm w
  have hraw : (pointwiseSecondFundamentalForm F p V W : Space) =
      normalComponent F p (chartHessian X p v w) := by
    simpa [F, V, W] using
      SurfaceImmersion.pointwiseSecondFundamentalForm_eq_normalComponent_chartHessian X p v w
  have hmem : (pointwiseSecondFundamentalForm F p V W : Space) ∈
      (chartTangentImage X p)ᗮ := by
    rw [SurfaceImmersion.chartTangentImage_eq_tangentImage X p]
    exact (pointwiseSecondFundamentalForm F p V W).property
  have hdiff : chartHessian X p v w -
      (pointwiseSecondFundamentalForm F p V W : Space) =
        tangentComponent F p (chartHessian X p v w) := by
    rw [hraw]
    have hdecomp := tangentComponent_add_normalComponent F p (chartHessian X p v w)
    exact (eq_sub_of_add_eq hdecomp).symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
  intro z hz
  have hz' : z ∈ (tangentImage F p)ᗮ := by
    rw [← SurfaceImmersion.chartTangentImage_eq_tangentImage X p]
    exact hz
  rw [hdiff]
  exact Submodule.inner_right_of_mem_orthogonal
    (tangentComponent_mem F p (chartHessian X p v w)) hz'

/-- The standalone surface's actual induced-metric Hilbert--Schmidt density of its
normal-valued second fundamental form. The frame is chosen fibrewise from the genuine pullback
Riemannian metric; it is not a field stored on the standalone surface. -/
noncomputable def SurfaceImmersion.intrinsicSecondFundamentalHilbertSchmidtSq
    {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) : ℝ := by
  let F := X.toC2Immersion
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace SurfaceModel q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane
      (fun q : M ↦ TangentSpace SurfaceModel q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let hE : Module.finrank ℝ Plane = 2 := by norm_num [Plane]
  let b := SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2 SurfaceModel hE p
  let II := ambientPointwiseSecondFundamentalForm F p
  exact ∑ i : Fin 2, ∑ j : Fin 2, ‖II (b i) (b j)‖ ^ 2

/-- The standalone chart-Hessian density is exactly the induced-metric
Hilbert--Schmidt density of the genuine internal second fundamental form. The proof transports
the chart's explicit Gram--Schmidt frame to the source tangent fibre, proves it orthonormal for
the induced metric, and then applies frame independence of the tensor norm. -/
theorem SurfaceImmersion.chartSecondFundamentalNormSq_eq_intrinsicSecondFundamentalHilbertSchmidtSq
    {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) :
    chartSecondFundamentalNormSq X p =
      SurfaceImmersion.intrinsicSecondFundamentalHilbertSchmidtSq X p := by
  let F := X.toC2Immersion
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace SurfaceModel q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Plane
      (fun q : M ↦ TangentSpace SurfaceModel q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : FiniteDimensional ℝ (TangentSpace SurfaceModel p) :=
    VectorBundle.finiteDimensional ℝ Plane (TangentSpace SurfaceModel) p
  letI : CompleteSpace (TangentSpace SurfaceModel p) :=
    FiniteDimensional.complete ℝ (TangentSpace SurfaceModel p)
  let hE : Module.finrank ℝ Plane = 2 := by norm_num [Plane]
  let T := tangentModelEquiv (I := SurfaceModel) p
  let D := chartDifferential X p
  have hchart (v : Plane) : D v = ambientDifferential F p (T.symm v) := by
    dsimp [D, F, T]
    rw [chartDifferential_eq_mvfderiv_comp_chartSymm X p]
    simp only [mfderivWithin_range_extChartAt_symm]
    rfl
  have hmetric (v w : Plane) :
      pullbackInner F p (T.symm v) (T.symm w) = inner ℝ (D v) (D w) := by
    rw [pullbackInner_apply, ← hchart v, ← hchart w]
  have hD : Function.Injective D := chartDifferential_injective X p
  let q : Fin 2 → TangentSpace SurfaceModel p :=
    fun i ↦ T.symm (orthonormalChartCoords X p i)
  have hq0 : inner ℝ (q 0) (q 0) = 1 := by
    change pullbackInner F p (T.symm (orthonormalChartCoords X p 0))
      (T.symm (orthonormalChartCoords X p 0)) = 1
    rw [hmetric, real_inner_self_eq_norm_sq,
      chartDifferential_orthonormalChartCoords_first_unit X p hD]
    norm_num
  have hq1 : inner ℝ (q 1) (q 1) = 1 := by
    change pullbackInner F p (T.symm (orthonormalChartCoords X p 1))
      (T.symm (orthonormalChartCoords X p 1)) = 1
    rw [hmetric, real_inner_self_eq_norm_sq,
      chartDifferential_orthonormalChartCoords_second_unit X p hD]
    norm_num
  have hq01 : inner ℝ (q 0) (q 1) = 0 := by
    change pullbackInner F p (T.symm (orthonormalChartCoords X p 0))
      (T.symm (orthonormalChartCoords X p 1)) = 0
    rw [hmetric]
    exact chartDifferential_orthonormalChartCoords_orthogonal X p hD
  have hq10 : inner ℝ (q 1) (q 0) = 0 := by
    rw [real_inner_comm]
    exact hq01
  have hq0norm : ‖q 0‖ = 1 := by
    have hsq : ‖q 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hq0
    nlinarith [norm_nonneg (q 0)]
  have hq1norm : ‖q 1‖ = 1 := by
    have hsq : ‖q 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hq1
    nlinarith [norm_nonneg (q 1)]
  have hq : Orthonormal ℝ q := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hq0norm, hq1norm, hq01, hq10]
  have hdim : Module.finrank ℝ (TangentSpace SurfaceModel p) = 2 := by
    exact (VectorBundle.finrank_eq ℝ Plane (TangentSpace SurfaceModel) p).trans hE
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace SurfaceModel p) := by
    rw [Fintype.card_fin, hdim]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace SurfaceModel p) :=
    (basisOfLinearIndependentOfCardEqFinrank hq.linearIndependent hcard).toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact hq)
  have hbcoe : ⇑b = q := by
    simp [b, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  let II := ambientPointwiseSecondFundamentalForm F p
  have hchartSum : chartSecondFundamentalNormSq X p =
      ∑ i : Fin 2, ∑ j : Fin 2, ‖II (q i) (q j)‖ ^ 2 := by
    unfold chartSecondFundamentalNormSq
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [SurfaceImmersion.chartSecondFundamentalNormal_eq_pointwiseSecondFundamentalForm]
    rfl
  have hframe :=
    SteklovLean.MinimalCoordinateTraceBasisIndependent.sum_norm_sq_eq_sum_norm_sq
      b (SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2
        SurfaceModel hE p) II
  rw [SurfaceImmersion.intrinsicSecondFundamentalHilbertSchmidtSq]
  change chartSecondFundamentalNormSq X p =
    ∑ i : Fin 2, ∑ j : Fin 2, ‖II
      ((SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2 SurfaceModel hE p) i)
      ((SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2 SurfaceModel hE p) j)‖ ^ 2
  calc
    chartSecondFundamentalNormSq X p =
        ∑ i : Fin 2, ∑ j : Fin 2, ‖II (b i) (b j)‖ ^ 2 := by
          rw [hchartSum]
          simp only [hbcoe]
    _ = ∑ i : Fin 2, ∑ j : Fin 2, ‖II
        ((SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2 SurfaceModel hE p) i)
        ((SteklovLean.SecondOrderPre.pointwiseOrthonormalBasisFin2 SurfaceModel hE p) j)‖ ^ 2 := hframe


end RealizationChallenge

end

section AxiomCheck


end AxiomCheck
