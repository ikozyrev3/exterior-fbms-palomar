module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import SteklovLean.ImmersionPullbackMetric

@[expose] public section

/-!
# Smooth scalar readings of the actual induced metric

The smooth pullback metric is a bilinear-form bundle section. Applying it
to two tangent sections produces a section of the trivial real line bundle;
this theorem extracts the genuine scalar function with the same regularity.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.ImmersionSmoothMetricInner

open ImmersionCoordinates ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option linter.style.haveILetI false in
set_option linter.unusedSectionVars false in
/-- For a smooth actual immersion, the induced metric pairing of two
globally Cⁿ tangent sections is a Cⁿ real function, at every finite order. -/
theorem inducedInner_contMDiff (n : ℕ∞ω) (hn : n ≤ ∞)
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (U V : ∀ p : M, TangentSpace I p)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) n (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) n (T% V)) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    ContMDiff I 𝓘(ℝ, ℝ) n (fun q => inner ℝ (U q) (V q)) := by
  intro g
  letI : RiemannianBundle (fun q : M => TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  let gs := smoothPullbackContMDiffRiemannianMetric F hF
  have hpair := (gs.contMDiff.of_le hn).clm_bundle_apply₂ hU hV
  intro q
  have hq := hpair q
  rw [Bundle.contMDiffAt_section] at hq
  have heq : (fun x => gs.inner x (U x) (V x)) =
      (fun x => inner ℝ (U x) (V x)) := by
    funext x
    rfl
  simpa [heq, Bundle.Trivial.fiberBundle_trivializationAt'] using hq

end SteklovLean.ImmersionSmoothMetricInner


