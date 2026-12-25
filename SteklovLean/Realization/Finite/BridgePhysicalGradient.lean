module

public import SteklovLean.Realization.Finite.BridgeGapConstant

@[expose] public section

noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

def physicalProjectedCoordinates {c : ℝ} (p q : HalfCylinder (Real.artanh c)) : ℝ × ℝ :=
  annulusRadius c p.1 • physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q)

theorem projected_radius_coordinates {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p q : HalfCylinder (Real.artanh c)) :
    projectedRadius p q = Real.sqrt ((physicalProjectedCoordinates p q).1^2 +
      (physicalProjectedCoordinates p q).2^2) := by
  have hh := annulusPhysicalPoleRadius_sq_normalized hc hc1 p.1 (Real.Angle.toReal p.2)
    (cylinderPoleCoordinates p q)
  change projectedRadius p q ^ 2 = _ at hh
  have h := Real.sq_sqrt (show 0 ≤ (physicalProjectedCoordinates p q).1^2 +
    (physicalProjectedCoordinates p q).2^2 by positivity)
  have h0 : 0 ≤ projectedRadius p q := norm_nonneg _
  have hs : (physicalProjectedCoordinates p q).1^2 + (physicalProjectedCoordinates p q).2^2 =
      annulusRadius c p.1^2*((physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q)).1^2 +
        (physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q)).2^2) := by
    unfold physicalProjectedCoordinates
    change (annulusRadius c p.1 * (physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q)).1)^2 +
      (annulusRadius c p.1 * (physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q)).2)^2 = _
    ring
  rw [hs] at h ⊢
  nlinarith [Real.sqrt_nonneg (annulusRadius c p.1^2*((physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q)).1^2 +
        (physicalRadiusNormalizedCoordinates p.1 (cylinderPoleCoordinates p q)).2^2))]


end SteklovLean.Realization.Finite.BridgeScale


