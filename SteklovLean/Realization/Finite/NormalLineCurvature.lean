module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.HigherCodimensionImmersionPointwiseSecondFundamentalForm
public import SteklovLean.Realization.Finite.ExteriorTarget
public import SteklovLean.SecondOrderPre

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionMinimalCoordinates
end SteklovLean.HigherCodimensionImmersionMinimalCoordinates

@[expose] public section

/-! The true normal line and equality of scalar and normal-valued curvature
norms on an actual surface immersed in Euclidean three-space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionNormalProjection HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionPointwiseSecondFundamentalForm
open HigherCodimensionImmersionMinimalCoordinates
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]


/-- The full normal-valued curvature norm computed in the actual induced
metric. The ambient norm equals the inherited normal-subspace norm. -/
def articleVectorIISquared (F : C2Immersion 3 (M := M) (𝓡∂ 2)) (p : M) : ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 (𝓡∂ 2) (by simp) p
  ∑ i : Fin 2, ∑ j : Fin 2,
    ‖(pointwiseSecondFundamentalForm F p (b j) (b i) : ExteriorAmbient)‖ ^ 2


end SteklovLean.Realization.Finite


