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
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.HigherCodimensionStandardExteriorFBMS
public import SteklovLean.Realization.Finite.RadialJacobi

@[expose] public section

/-! Ordinary radial derivatives versus the geometric Jacobi operator.
The source is the full shifted half-cylinder with its angular quotient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open HigherCodimensionStandardExteriorFBMS (standardBasis)


@[fun_prop] theorem radialW_contDiff : ContDiff ℝ ∞ radialW := by
  have he : radialW = fun t => Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [he]
  exact Real.contDiff_sinh.div Real.contDiff_cosh (fun t => (Real.cosh_pos t).ne')

@[fun_prop] theorem upsilon_contDiff (c : ℝ) : ContDiff ℝ ∞ (upsilon c) := by
  unfold upsilon
  fun_prop


end SteklovLean.Realization.Finite


