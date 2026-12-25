module

public import SteklovLean.Realization.Finite.ArticleCatenoidTail
public import SteklovLean.Realization.Finite.BridgeGapConstant
public import SteklovLean.Realization.Finite.PhysicalRadiusLogarithm

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

/-- Exact decomposition of the physical logarithmic remainder into the
cylinder regular remainder and the geometric logarithmic correction. -/
theorem gap_remainder_identity {c a : ℝ} (hc : 0 < c) (hc1 : c < 1) (ha : 0 < a)
    (p q : HalfCylinder (Real.artanh c)) (hne : q ≠ p)
    (hp : 0 < projectedRadius p q) (u : ℝ) :
    u - articleCatenoidLogTail a (projectedRadius p q) =
      (u - a*Real.log (cylinderFlatPoleRadius p q) -
        a*Real.log (2*annulusRadius c p.1/a)) -
        a*(Real.log (1+physicalRadiusLogIncrement p.1 (cylinderPoleCoordinates p q))/2) := by
  have hr := annulusRadius_pos hc hc1 p.1
  have hn := cylinderPoleCoordinates_ne_zero p q hne
  have hid := annulusPhysicalPoleRadius_log_identity hc hc1 p.1 (Real.Angle.toReal p.2) hn hp
  change Real.log (projectedRadius p q) - Real.log (cylinderFlatPoleRadius p q) -
    Real.log (annulusRadius c p.1) = _ at hid
  have he : Real.log (2*annulusRadius c p.1/a) = Real.log (2/a)+Real.log (annulusRadius c p.1) := by
    rw [← Real.log_mul (by positivity) hr.ne']
    congr 1
    ring
  unfold articleCatenoidLogTail
  rw [Real.log_mul (by positivity) hp.ne',he]
  nlinarith [congrArg (a * ·) hid]

end SteklovLean.Realization.Finite.BridgeScale


