module

public import SteklovLean.Realization.Finite.GreenPoleRegularPartIdentification
public import SteklovLean.Realization.Finite.InteriorGreenMeanCritical

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite


/-- The ORIGINAL native interior field is exactly its actual mean plus
the direct logarithm and the full regularized positive-frequency field. -/
theorem interiorCylinderPoleField_eq_mean_log_positive {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c)
    (q : {q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) // q ≠ p.1})
    (phi : ℝ) (hphase : (q.1.2 : Real.Angle) - (p.1.2 : Real.Angle) = (phi : Real.Angle)) :
    interiorCylinderPoleField c p q = interiorGreenMean c q.1.1 p.1.1 +
      dampedLogKernel |(q.1.1 : ℝ) - p.1.1| phi + greenRegularizedPositiveField c p.1.1 ((q.1.1 : ℝ),phi) := by
  rw [interiorCylinderPoleField_eq_mean_log_remainder hc hc1 p q phi hphase,
    greenRegularizedPositiveField_eq_old_remainder hc hc1 p.2 ((q.1.1 : ℝ),phi) q.1.1.2]
  unfold greenPositiveRemainderSum
  ring


end SteklovLean.Realization.Finite


