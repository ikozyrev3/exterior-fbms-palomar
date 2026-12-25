module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.HigherCodimensionStandardExteriorFBMS
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

/-! Thickening a properly embedded zero section to an injective open tube.
Shells are taken in the target, so coincident images are tested in a single
compact neighbourhood even when the base is noncompact. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace SteklovLean.Realization.Finite.ProperTube

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
  {f : X → ExteriorAmbient} {S V : Set X}


open Metric Manifold
open scoped ContDiff Manifold


open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionChartConormal
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {F : C2Immersion 3 (M := M) (𝓡∂ 2)}


open Bundle
open HigherCodimensionStandardExteriorFBMS (standardBasis)
abbrev Phase := ExteriorAmbient × ExteriorAmbient
abbrev SprayFlow := Phase × ℝ → Phase


section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H X] [IsManifold I 1 X]

end


end SteklovLean.Realization.Finite.ProperTube


