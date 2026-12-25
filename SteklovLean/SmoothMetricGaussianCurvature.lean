module

public import SteklovLean.RiemannianGaussianCurvature

@[expose] public section

/-! Invariant Gaussian curvature of an explicit smooth metric, including the attached cap metric. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Module
open scoped ContDiff Manifold
namespace SteklovLean.SmoothMetricGaussianCurvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- The actual intrinsic Gaussian scalar of the supplied smooth metric.
The auxiliary basis chooses frames only; the value is proved independent of it. -/
def scalar (e : Basis (Fin 2) ℝ E) : M → ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  RiemannianGaussianCurvature.gaussianScalar I e

/-- Every supplied smooth surface metric has continuous intrinsic Gaussian curvature. -/
theorem continuous_scalar (e : Basis (Fin 2) ℝ E) : Continuous (scalar I g e) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.of_le (by simp),fun _ _ _ => rfl⟩
  exact RiemannianGaussianCurvature.continuous_gaussianScalar I e

end SteklovLean.SmoothMetricGaussianCurvature


