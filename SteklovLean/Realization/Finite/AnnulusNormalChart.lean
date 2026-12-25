module

public import SteklovLean.Realization.Finite.AnnulusBoundaryVariation
public import SteklovLean.Realization.Finite.AnnulusNormalJets

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FraserSargentHalfCylinderCharts
end SteklovLean.FraserSargentHalfCylinderCharts
namespace SteklovLean.HigherCodimensionImmersionInducedMetric
end SteklovLean.HigherCodimensionImmersionInducedMetric

@[expose] public section

/-! Normal-reading identities tied to the actual annulus atlas and tangent map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open FraserSargentHalfCylinderCharts
open MazetMendesParametrization (Ambient)
open HigherCodimensionImmersionInducedMetric

theorem annulusNormalTime_shape (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    annulusNormalTimeVector t θ = (neckScale c / annulusRadius c t ^ 2) • annulusTimeVector c t θ := by
  have hs := (neckScale_pos hc hc1).ne'
  have ht := (Real.cosh_pos t).ne'
  have hp : 1 - Real.tanh t ^ 2 = 1 / Real.cosh t ^ 2 := radialW_potential t
  ext i
  fin_cases i <;> simp [annulusNormalTimeVector, annulusTimeVector, annulusRadius, hp]
  all_goals field_simp <;> ring

theorem annulusNormalAngle_shape (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    annulusNormalAngleVector t θ = (-(neckScale c / annulusRadius c t ^ 2)) • annulusAngleVector c t θ := by
  have hs := (neckScale_pos hc hc1).ne'
  have ht := (Real.cosh_pos t).ne'
  ext i
  fin_cases i <;> simp [annulusNormalAngleVector, annulusAngleVector, annulusRadius]
  all_goals field_simp <;> ring


end SteklovLean.Realization.Finite


