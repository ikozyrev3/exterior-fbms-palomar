module

public import SteklovLean.HigherCodimensionStandardExteriorFBMS
public import SteklovLean.MazetMendesHalfCylinder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.MazetMendesLocalThickening
end SteklovLean.MazetMendesLocalThickening
namespace SteklovLean.MazetMendesManifoldDifferential
end SteklovLean.MazetMendesManifoldDifferential

@[expose] public section

/-! # Actual induced metric and boundary geometry of Mazet–Mendes

The constructed C2 immersion is connected to the inherited geometric metric
and conormal APIs, retaining the literal standard half-cylinder source.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.MazetMendesBoundaryGeometry
open FraserSargentHalfCylinderCharts (boundaryChart exists_boundaryChart)
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesHalfCylinder MazetMendesParametrization MazetMendesProfiles
open MazetMendesManifoldDifferential MazetMendesLocalThickening
open HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionChartConormal
open HigherCodimensionStandardExteriorFBMS (standardBasis)


/-- The actual global position read at the centre of its chosen chart. -/
theorem position_extChartCentre (α : ℝ) (q : HalfCylinder 0) :
    exteriorPosition α q = position α (q.1 : ℝ)
      (extChartAt (𝓡∂ 2) q q 1) := by
  let a := (exists_boundaryChart 0 q).choose
  have h := chart_reading α a (boundaryChart 0 a q)
  rw [(boundaryChart 0 a).left_inv (exists_boundaryChart 0 q).choose_spec] at h
  change exteriorPosition α q = position α
    ((q.1 : ℝ)-0) (extChartAt (𝓡∂ 2) q q 1) at h
  simpa only [sub_zero] using h


end SteklovLean.MazetMendesBoundaryGeometry


