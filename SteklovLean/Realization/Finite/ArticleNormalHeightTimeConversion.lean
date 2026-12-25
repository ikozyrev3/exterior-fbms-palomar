module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ArticleAuxiliaryAmbientMetric

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionCoordinates
end SteklovLean.HigherCodimensionImmersionCoordinates

@[expose] public section

/-! Conversion of Euclidean normal heights to the exact auxiliary time. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates

/-- The pinned auxiliary conformal factor is at most one on the actual
exterior. -/
theorem articleSectionTwoAuxiliaryAmbientOmega_le_one_of_exterior
    (p : ExteriorAmbient) (hp : 1 ≤ ‖p‖) :
    articleSectionTwoAuxiliaryAmbientOmega p ≤ 1 := by
  rw [articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior hp]
  apply Real.exp_le_one_iff.mpr
  have hlog : 0 ≤ Real.log ‖p‖ := Real.log_nonneg hp
  have ht : 0 ≤ 1 - Real.smoothTransition (‖p‖ - 2) := by
    linarith [Real.smoothTransition.le_one (‖p‖ - 2)]
  exact neg_nonpos.mpr (mul_nonneg ht hlog)


end SteklovLean.Realization.Finite


