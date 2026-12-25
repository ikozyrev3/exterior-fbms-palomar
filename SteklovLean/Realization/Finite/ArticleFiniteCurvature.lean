module

public import SteklovLean.Realization.Finite.IntrinsicOrientedNormal
public import SteklovLean.Realization.Finite.NormalLineCurvature
public import SteklovLean.SobolevObstruction

@[expose] public section

/-! Actual induced area and finite-curvature exhaustion on arbitrary article
surfaces. No regular-end charts or compactification are assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold MeasureTheory Topology
open scoped ContDiff Manifold ENNReal
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open HigherCodimensionStandardExteriorFBMS (standardBasis)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Canonical area of the ACTUAL induced metric, with basis-Haar normalization. -/
def articleAreaMeasure (F : C2Immersion 3 (M := M) (𝓡∂ 2)) : Measure M := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (𝓡∂ 2) p) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun p : M ↦ TangentSpace (𝓡∂ 2) p) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  exact Pointwise.riemannianMeasure (𝓡∂ 2) standardBasis.addHaar standardBasis

theorem articleVectorIISquared_nonneg (F : C2Immersion 3 (M := M) (𝓡∂ 2)) (p : M) :
    0 ≤ articleVectorIISquared F p := by
  unfold articleVectorIISquared
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The literal integrability hypothesis on the true geometric curvature
and true induced area, independent of a choice of unit normal. -/
def ArticleExteriorMinimalSurface.HasFiniteTotalCurvature
    {F : C2Immersion 3 (M := M) (𝓡∂ 2)} (_S : ArticleExteriorMinimalSurface F) : Prop :=
  Integrable (articleVectorIISquared F) (articleAreaMeasure F)


/-- Actual curvature measure, with density the full geometric squared
second fundamental form relative to the canonical induced area. -/
def articleCurvatureMeasure (F : C2Immersion 3 (M := M) (𝓡∂ 2)) : Measure M :=
  (articleAreaMeasure F).withDensity (fun p ↦ ENNReal.ofReal (articleVectorIISquared F p))


end SteklovLean.Realization.Finite


