module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.FraserSargentProperEmbedding

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! Two explicit complex boundary charts on the actual glued filling.
This adds a bordered coordinate atlas without changing its topology or its
previously constructed real smooth structure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FinitePunctureValueGluing

abbrev ComplexRightHalfPlane := {w : ℂ // 0 ≤ w.re}


end SteklovLean.Realization.Finite


