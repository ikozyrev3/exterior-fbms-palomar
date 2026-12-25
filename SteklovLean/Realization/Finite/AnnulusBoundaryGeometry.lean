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
public import SteklovLean.Realization.Finite.AnnulusSmooth

@[expose] public section

/-! Actual metric conormal of the article immersion on its shifted carrier.
Every normalization and ambient differential is computed from its induced metric.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts (boundaryChart exists_boundaryChart)
open MazetMendesParametrization (Ambient)
open HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionChartConormal
open HigherCodimensionStandardExteriorFBMS (standardBasis)
local instance localInstance_a29399bd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


theorem annulus_position_extChartCentre (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (q : HalfCylinder (Real.artanh c)) :
    annulusCylinderPosition c q = annulusPosition c q.1 (extChartAt (𝓡∂ 2) q q 1) := by
  let a := (exists_boundaryChart (Real.artanh c) q).choose
  have h := annulusCylinderPosition_chart hc hc1 a (boundaryChart (Real.artanh c) a q)
  rw [(boundaryChart (Real.artanh c) a).left_inv
    (exists_boundaryChart (Real.artanh c) q).choose_spec] at h
  change annulusCylinderPosition c q = MazetMendesParametrization.position
    (Real.arccos c) ((q.1 : ℝ) - Real.artanh c) (extChartAt (𝓡∂ 2) q q 1) at h
  have hp := annulusPosition_shift hc hc1 ((q.1 : ℝ) - Real.artanh c)
    (extChartAt (𝓡∂ 2) q q 1)
  simp only [sub_add_cancel] at hp
  exact h.trans hp.symm


end SteklovLean.Realization.Finite


