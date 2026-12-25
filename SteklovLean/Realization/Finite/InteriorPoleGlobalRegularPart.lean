module

public import SteklovLean.Realization.Finite.LogarithmicPoleSmoothCorrection
public import SteklovLean.Realization.Finite.PoleFieldRegularPart

@[expose] public section

/-! Global physical-strip identity for the actual interior-cylinder pole.
The local flat logarithm is removed exactly at every non-pole target, not
only eventually near the source. -/

noncomputable section
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- The actual interior-cylinder field minus its native flat log radius is
the actual regular part at every target distinct from the source. The angular
coordinate is the canonical `Real.Angle.toReal` representative in `(-pi,pi]`.
-/
theorem interiorCylinderPoleField_sub_log_flat_eq_regularPart
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c)
    (q : HalfCylinder (Real.artanh c)) (hne : q ≠ p.1) :
    interiorCylinderPoleField c p ⟨q, hne⟩ -
      Real.log (cylinderFlatPoleRadius p.1 q) =
        interiorCylinderPoleRegularPart c p q := by
  have hcoordne := cylinderPoleCoordinates_ne_zero p.1 q hne
  have htheta : |(cylinderPoleCoordinates p.1 q).2| ≤ Real.pi := by
    have hmem : (cylinderPoleCoordinates p.1 q).2 ∈ Set.Ioc (-Real.pi) Real.pi := by
      exact Real.Angle.toReal_mem_Ioc _
    rw [abs_le]
    rcases hmem with ⟨hlo, hhi⟩
    constructor <;> linarith
  have hlog := dampedLogKernel_sub_log_radius_eq_logarithmicPoleCorrection
    hcoordne htheta
  have hangle : ((cylinderPoleCoordinates p.1 q).2 : Real.Angle) =
      (q.2 : Real.Angle) - (p.1.2 : Real.Angle) := Real.Angle.coe_toReal _
  have hregular : (q.1 : ℝ) ≠ p.1.1 ∨
      ((cylinderPoleCoordinates p.1 q).2 : Real.Angle) ≠ 0 := by
    rw [hangle]
    exact halfCylinder_ne_pole_separation p.1 q hne
  have hsum := greenAngleNonzeroSum_coe_log_decomposition
    hc hc1 q.1.2 p.1.1.2 hregular
  change (robinGreenCoefficient c 0 q.1 p.1.1 -
      radialW p.1.1 * upsilon c q.1 / criticality c +
      greenAngleNonzeroSum c q.1 p.1.1
        ((q.2 : Real.Angle) - (p.1.2 : Real.Angle))) -
      Real.log (cylinderFlatPoleRadius p.1 q) = _
  rw [← hangle, hsum]
  dsimp only [interiorCylinderPoleRegularPart, cylinderFlatPoleRadius,
    cylinderPoleCoordinates, greenPositiveRemainderSum] at hlog ⊢
  linear_combination hlog

end SteklovLean.Realization.Finite


