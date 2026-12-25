module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.GraphFrameChanges

@[expose] public section

/-! Constructing the planar isometry induced by an actual spatial Euclidean
isometry fixing the vertical unit vector, then its exact affine block form. -/
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite


def graphPlaneProjectionLinear : ExteriorAmbient →ₗ[ℝ] ℂ where
  toFun := graphPlaneProjection
  map_add' := by intro x y; apply Complex.ext <;> simp [graphPlaneProjection]
  map_smul' := by intro r x; apply Complex.ext <;> simp [graphPlaneProjection]


end SteklovLean.Realization.Finite


