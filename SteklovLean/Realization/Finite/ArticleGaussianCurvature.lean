module

public import SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry
public import SteklovLean.ImmersionGlobalGaussScalarEquality
public import SteklovLean.ImmersionIntrinsicGaussianComparison
public import SteklovLean.MinimalCoordinateTraceBasisIndependent
public import SteklovLean.Realization.Finite.ArticleFiniteCurvature

@[expose] public section

/-! Intrinsic Gaussian curvature of the actual article metric and exact
adapters to the established full-source Gauss equation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace BigOperators
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open HigherCodimensionStandardExteriorFBMS (standardBasis)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Exact fixed-three-dimensional adapter: SAME map, source and immersion. -/
def articleImmersion3 (F : C2Immersion 3 (M := M) (𝓡∂ 2)) :
    ImmersionCoordinates.C2Immersion (M := M) (𝓡∂ 2) := ⟨F.toFun,F.isImmersion⟩


theorem articleImmersion3_smoothMetric (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ,ExteriorAmbient) ∞ F.toFun) :
    ImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric (articleImmersion3 F) hF =
      smoothPullbackContMDiffRiemannianMetric F hF := by rfl

/-- Both interfaces compute the SAME actual normal-valued geometric tensor. -/
theorem articleImmersion3_secondFundamental (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    (p : M) (v w : TangentSpace (𝓡∂ 2) p) :
    (ImmersionPointwiseSecondFundamentalForm.pointwiseSecondFundamentalForm
      (articleImmersion3 F) p v w : ExteriorAmbient) =
      (pointwiseSecondFundamentalForm F p v w : ExteriorAmbient) := by rfl

/-- Intrinsic curvature of the ACTUAL smooth induced metric, defined through
its Levi--Civita/Riemann curvature, rather than prescribed as -|A|²/2. -/
def ArticleExteriorMinimalSurface.gaussianCurvature
    {F : C2Immersion 3 (M := M) (𝓡∂ 2)} (S : ArticleExteriorMinimalSurface F) : M → ℝ :=
  SmoothMetricGaussianCurvature.scalar (𝓡∂ 2)
    (smoothPullbackContMDiffRiemannianMetric F S.geometry.smooth) standardBasis

theorem ArticleExteriorMinimalSurface.gaussianCurvature_continuous
    {F : C2Immersion 3 (M := M) (𝓡∂ 2)} (S : ArticleExteriorMinimalSurface F) :
    Continuous S.gaussianCurvature :=
  SmoothMetricGaussianCurvature.continuous_scalar (𝓡∂ 2) _ standardBasis

/-- The genuine intrinsic curvature equals the existing full-source Gauss
contraction, on every original point including compact core and boundary. -/
theorem ArticleExteriorMinimalSurface.gaussianCurvature_eq_canonical
    {F : C2Immersion 3 (M := M) (𝓡∂ 2)} (S : ArticleExteriorMinimalSurface F) (p : M) :
    S.gaussianCurvature p =
      ImmersionGlobalMinimalGaussSign.canonicalExtrinsicGaussScalar
        (articleImmersion3 F) (by simp) p := by
  unfold ArticleExteriorMinimalSurface.gaussianCurvature
  rw [← articleImmersion3_smoothMetric F S.geometry.smooth,
    ImmersionIntrinsicGaussianComparison.scalar_eq_native,
    ImmersionGlobalGaussScalarEquality.nativeGaussianScalar_eq_canonicalExtrinsic
      (articleImmersion3 F) S.geometry.smooth (by simp)]

/-- Minimality and the full Gauss equation DERIVE K=-|A|²/2 for the
actual intrinsic Levi--Civita curvature and true full geometric curvature norm. -/
theorem ArticleExteriorMinimalSurface.gaussianCurvature_eq_neg_half
    {F : C2Immersion 3 (M := M) (𝓡∂ 2)} (S : ArticleExteriorMinimalSurface F) (p : M) :
    S.gaussianCurvature p = -(articleVectorIISquared F p)/2 := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 (𝓡∂ 2) (by simp) p
  let II := ImmersionMinimalCoordinates.ambientPointwiseSecondFundamentalForm (articleImmersion3 F) p
  have hs : ∀ v w, II v w = II w v := by
    intro v w
    simp only [II, ImmersionMinimalCoordinates.ambientPointwiseSecondFundamentalForm_apply,
      articleImmersion3_secondFundamental]
    exact congrArg (fun z : (HigherCodimensionImmersionNormalProjection.tangentImage F p)ᗮ ↦
      (z : ExteriorAmbient))
      (HigherCodimensionImmersionSecondFundamentalFormSymmetry.pointwiseSecondFundamentalForm_symm F p w v)
  have hmean : MinimalCoordinateTrace.meanCurvature b II = 0 := S.geometry.minimal p
  have htrace : MinimalCoordinateTrace.traceII b II = 0 := by
    rw [← MinimalCoordinateTrace.two_smul_meanCurvature,hmean]
    simp
  have hA : (∑ a : Fin 2, ∑ d : Fin 2, ‖II (b a) (b d)‖ ^ 2) = articleVectorIISquared F p := by
    simp only [II, ImmersionMinimalCoordinates.ambientPointwiseSecondFundamentalForm_apply,
      articleImmersion3_secondFundamental]
    change (∑ a : Fin 2, ∑ d : Fin 2,
      ‖(pointwiseSecondFundamentalForm F p (b a) (b d) : ExteriorAmbient)‖ ^ 2) =
      ∑ a : Fin 2, ∑ d : Fin 2,
        ‖(pointwiseSecondFundamentalForm F p (b d) (b a) : ExteriorAmbient)‖ ^ 2
    exact Finset.sum_comm
  have hK : S.gaussianCurvature p = MinimalCoordinateTraceBasisIndependent.gaussContraction b II :=
    (S.gaussianCurvature_eq_canonical p).trans (by rfl)
  have h := MinimalCoordinateTraceBasisIndependent.two_gaussContraction_eq_trace_sq_sub_hilbertSchmidt b II hs
  rw [htrace,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_sub,hA,← hK] at h
  linarith


/-- Regularity of the true squared second form is DERIVED from intrinsic
curvature and the Gauss equation, with no measurability premise. -/
theorem ArticleExteriorMinimalSurface.curvatureSquared_continuous
    {F : C2Immersion 3 (M := M) (𝓡∂ 2)} (S : ArticleExteriorMinimalSurface F) :
    Continuous (articleVectorIISquared F) := by
  have he : articleVectorIISquared F = fun p ↦ (-2 : ℝ)*S.gaussianCurvature p := by
    funext p
    rw [S.gaussianCurvature_eq_neg_half]
    ring
  rw [he]
  exact continuous_const.mul S.gaussianCurvature_continuous

/-- Equivalence with the literal finite extended nonnegative curvature
integral, whose measurability follows from the genuine geometry. -/
theorem ArticleExteriorMinimalSurface.finiteTotalCurvature_iff_lintegral
    {F : C2Immersion 3 (M := M) (𝓡∂ 2)} (S : ArticleExteriorMinimalSurface F) :
    S.HasFiniteTotalCurvature ↔
      (∫⁻ p, ENNReal.ofReal (articleVectorIISquared F p) ∂articleAreaMeasure F) < ⊤ := by
  change Integrable (articleVectorIISquared F) (articleAreaMeasure F) ↔ _
  exact (lintegral_ofReal_ne_top_iff_integrable S.curvatureSquared_continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (articleVectorIISquared_nonneg F))).symm.trans
    lt_top_iff_ne_top.symm

end SteklovLean.Realization.Finite


