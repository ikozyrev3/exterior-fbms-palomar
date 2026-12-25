module

public import SteklovLean.Realization.Finite.ExteriorMinimalCore

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionLeviCivita
end SteklovLean.HigherCodimensionImmersionLeviCivita

@[expose] public section

/-! Scalar curvature conventions of Definition efbms for an actual immersed
surface and a specified normal field. No existence of a global normal is assumed
implicitly; orientability remains a separate geometric obligation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Bundle Manifold
open scoped BigOperators ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open HigherCodimensionImmersionMinimalCoordinates HigherCodimensionImmersionGaussFormula
open HigherCodimensionMinimalCoordinateTrace HigherCodimensionImmersionLeviCivita

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]


/-- The article scalar A(X,Y), with the derivative in direction X of an
extension of Y. The pointwise normal-valued form is a genuine geometric tensor. -/
def articleScalarA (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    (N : M → ExteriorAmbient) (p : M) (X Y : TangentSpace (𝓡∂ 2) p) : ℝ :=
  inner ℝ (pointwiseSecondFundamentalForm F p Y X : ExteriorAmbient) (N p)


/-- Sum-trace convention, with the genuine induced-metric orthonormal frame. -/
def articleScalarH (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    (N : M → ExteriorAmbient) (p : M) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 (𝓡∂ 2) (by simp) p
  ∑ i : Fin 2, articleScalarA F N p (b i) (b i)

theorem articleScalarH_eq_two_inner_meanCurvature
    (F : C2Immersion 3 (M := M) (𝓡∂ 2)) (N : M → ExteriorAmbient) (p : M) :
    articleScalarH F N p = 2 * inner ℝ (pointwiseMeanCurvature F (by simp) p) (N p) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  simp [articleScalarH, articleScalarA, pointwiseMeanCurvature, meanCurvature,
    traceII, sum_inner, inner_add_left, real_inner_smul_left,
    ambientPointwiseSecondFundamentalForm_apply] <;> ring

/-- The inherited half-trace vector convention implies the article's scalar
sum-trace vanishes, with its factor two explicitly proved above. -/
theorem ArticleExteriorMinimalCore.scalarH_zero {F : C2Immersion 3 (M := M) (𝓡∂ 2)}
    (G : ArticleExteriorMinimalCore F) (N : M → ExteriorAmbient) (p : M) :
    articleScalarH F N p = 0 := by
  rw [articleScalarH_eq_two_inner_meanCurvature, show pointwiseMeanCurvature F (by simp) p = 0 from G.minimal p]
  simp


end SteklovLean.Realization.Finite


