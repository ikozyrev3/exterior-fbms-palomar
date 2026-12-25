module

public import SteklovLean.Realization.Finite.ExteriorScalarCurvature

@[expose] public section

/-! Basis-independent scalar contractions, followed by exact adapters for
an arbitrary actual immersed surface. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators RealInnerProductSpace
namespace SteklovLean.Realization.Finite

section LinearAlgebra
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    (B : T →L[ℝ] T →L[ℝ] ℝ)

/-- Scalar trace is the trace of the actual Riesz-represented operator. -/
theorem scalarContraction_eq_operatorTrace (b : OrthonormalBasis (Fin 2) ℝ T) :
    (∑ i, B (b i) (b i)) =
      (InnerProductSpace.continuousLinearMapOfBilin B).toLinearMap.trace ℝ T := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change B (b i) (b i) = inner ℝ (b i) (InnerProductSpace.continuousLinearMapOfBilin B (b i))
  rw [real_inner_comm]
  exact (InnerProductSpace.continuousLinearMapOfBilin_apply B (b i) (b i)).symm

theorem scalarContraction_frame_independent (b c : OrthonormalBasis (Fin 2) ℝ T) :
    (∑ i, B (b i) (b i)) = ∑ i, B (c i) (c i) := by
  rw [scalarContraction_eq_operatorTrace, scalarContraction_eq_operatorTrace]


end LinearAlgebra

open Bundle Manifold
open scoped ContDiff Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionMinimalCoordinates
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Continuous scalar bilinear realization of the actual geometric form. -/
def articleScalarBilinear (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    (N : M → ExteriorAmbient) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
    TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
  (((ContinuousLinearMap.compL ℝ (TangentSpace (𝓡∂ 2) p) ExteriorAmbient ℝ)
    (innerSL ℝ (N p))).comp (ambientPointwiseSecondFundamentalForm F p)).flip

theorem articleScalarBilinear_apply (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    (N : M → ExteriorAmbient) (p : M) (X Y : TangentSpace (𝓡∂ 2) p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
    articleScalarBilinear F N p X Y = articleScalarA F N p X Y := by
  simp [articleScalarBilinear, articleScalarA, real_inner_comm]

/-- The article H equals its contraction in EVERY actual induced-metric
orthonormal frame. -/
theorem articleScalarH_eq_in_any_frame (F : C2Immersion 3 (M := M) (𝓡∂ 2))
    (N : M → ExteriorAmbient) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) p),
      articleScalarH F N p = ∑ i, articleScalarA F N p (b i) (b i) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro b
  letI : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) p) := Module.Finite.of_basis b.toBasis
  letI : CompleteSpace (TangentSpace (𝓡∂ 2) p) := FiniteDimensional.complete ℝ _
  let c := SecondOrderPre.pointwiseOrthonormalBasisFin2 (𝓡∂ 2) (by simp) p
  simpa only [articleScalarBilinear_apply, articleScalarH, c] using
    scalarContraction_frame_independent (articleScalarBilinear F N p) c b


end SteklovLean.Realization.Finite


