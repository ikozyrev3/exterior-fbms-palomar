module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.FraserSargentProperEmbedding

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FraserSargentHalfCylinderCharts
end SteklovLean.FraserSargentHalfCylinderCharts

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts


theorem circle_toReal_add_coe (α : AddCircle (2 * Real.pi)) (θ : ℝ) :
    ((Real.Angle.toReal α + θ : ℝ) : AddCircle (2 * Real.pi)) = α + (θ : AddCircle (2 * Real.pi)) := by
  have hα : ((Real.Angle.toReal α : ℝ) : AddCircle (2 * Real.pi)) = α := Real.Angle.coe_toReal _
  change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) (Real.Angle.toReal α + θ) = _
  rw [map_add]
  change ((Real.Angle.toReal α : ℝ) : AddCircle (2 * Real.pi)) + (θ : AddCircle (2 * Real.pi)) = _
  rw [hα]


end SteklovLean.Realization.Finite


