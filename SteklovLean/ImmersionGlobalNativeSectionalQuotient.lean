module

public import SteklovLean.ImmersionGlobalNativeCurvatureRegularity

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.RegularEndCompactCore
end SteklovLean.RegularEndCompactCore
namespace SteklovLean.RegularEndGraph
end SteklovLean.RegularEndGraph

@[expose] public section

/-!
# Native sectional curvature in a supplied global tangent frame

For any globally C² pair of tangent fields on a smooth immersion, the
actual induced-Levi curvature numerator and Gram determinant are
continuous. Their quotient is continuous wherever the frame is linearly
independent. Frame independence and the global Gauss equation are separate
steps; this module does not identify this quotient with the extrinsic scalar.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.ImmersionGlobalNativeSectionalQuotient

open ImmersionCoordinates ImmersionPullbackMetric
open ImmersionGlobalNativeCurvatureRegularity
open RegularEndCompactCore RegularEndGraph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- Numerator of the genuine induced-Levi sectional-curvature quotient
in two supplied tangent fields. -/
def nativeMetricNumerator (F : C2Immersion (M := M) I)
    (X Y : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  inner ℝ (globalNativeRiemann F X Y Y p) (X p)

/-- Gram determinant of the two genuine tangent fields in the induced metric. -/
def nativeGramDet (F : C2Immersion (M := M) I)
    (X Y : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  inner ℝ (X p) (X p) * inner ℝ (Y p) (Y p) -
    inner ℝ (X p) (Y p) ^ 2

/-- The actual sectional quotient in a supplied pair of tangent fields.
It is meaningful where `nativeGramDet` is nonzero. -/
def nativeSectionalQuotient (F : C2Immersion (M := M) I)
    (X Y : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  nativeMetricNumerator F X Y p / nativeGramDet F X Y p

set_option linter.style.haveILetI false in
set_option linter.unusedSectionVars false in
/-- Linear independence of the two actual tangent vectors makes the
induced Gram determinant strictly positive. -/
theorem nativeGramDet_pos_of_linearIndependent
    (F : C2Immersion (M := M) I)
    (X Y : ∀ p : M, TangentSpace I p) (p : M)
    (hli : LinearIndependent ℝ ![X p, Y p]) :
    0 < nativeGramDet F X Y p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  have hdet : 0 < (Matrix.gram ℝ ![X p, Y p]).det :=
    (Matrix.posDef_gram_of_linearIndependent hli).det_pos
  have heq : nativeGramDet F X Y p = (Matrix.gram ℝ ![X p, Y p]).det := by
    simp [nativeGramDet, Matrix.det_fin_two, Matrix.gram_apply, real_inner_comm, sq]
  rwa [heq]


abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H₀ M₀ : Type*} [TopologicalSpace H₀] [TopologicalSpace M₀]
  [MeasurableSpace M₀] [BorelSpace M₀] [SecondCountableTopology M₀] [T2Space M₀]
  {I₀ : ModelWithCorners ℝ GraphBase H₀} [ChartedSpace H₀ M₀]
  [IsManifold I₀ ∞ M₀]


end SteklovLean.ImmersionGlobalNativeSectionalQuotient


