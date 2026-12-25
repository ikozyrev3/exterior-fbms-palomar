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
public import SteklovLean.Realization.Finite.RadialJacobi

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

/-! Actual induced area/curvature density and its finite radial integral.
The global intrinsic measure identification remains separate and explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Manifold MeasureTheory
open scoped Manifold Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open HigherCodimensionImmersionPullbackMetric


/-- Limit of the genuine radial normal profile. -/
theorem radialW_tendsto_one : Tendsto radialW atTop (𝓝 1) := by
  have hf (t : ℝ) : radialW t =
      (1 - Real.exp (-t) ^ 2) / (1 + Real.exp (-t) ^ 2) := by
    rw [radialW, Real.tanh_eq, Real.exp_neg]
    field_simp
    <;> ring
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have hl : Tendsto (fun t : ℝ => (1 - Real.exp (-t) ^ 2) / (1 + Real.exp (-t) ^ 2)) atTop (𝓝 1) := by
    convert ((tendsto_const_nhds (x := (1 : ℝ))).sub he).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add he) (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0) using 1 <;> norm_num
  exact hl.congr (fun t => (hf t).symm)


end SteklovLean.Realization.Finite


