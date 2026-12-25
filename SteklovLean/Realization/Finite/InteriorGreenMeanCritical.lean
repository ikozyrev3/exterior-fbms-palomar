module

public import SteklovLean.Realization.Finite.CylinderGreenField
public import SteklovLean.Realization.Finite.SelfForceFarHeight

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Asymptotics
namespace SteklovLean.Realization.Finite

/-- The ORIGINAL rotational mean of I, including its homogeneous subtraction. -/
def interiorGreenMean (c t s : ℝ) : ℝ :=
  greenZeroKernel c t s - radialW s * upsilon c t / criticality c

/-- Literal identification of the mean in the original native field. -/
theorem interiorCylinderPoleField_eq_mean_add_nonzero (c : ℝ) (p : InteriorCylinderPole c)
    (q : {q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) // q ≠ p.1}) :
    interiorCylinderPoleField c p q = interiorGreenMean c q.1.1 p.1.1 +
      greenAngleNonzeroSum c q.1.1 p.1.1 ((q.1.2 : Real.Angle) - (p.1.2 : Real.Angle)) := by
  rfl

/-- Exact cancellation on the lower radial branch, on the original coefficient. -/
theorem interiorGreenMean_left (c : ℝ) {t s : ℝ} (h : t ≤ s) :
    interiorGreenMean c t s = 0 := by
  unfold interiorGreenMean
  rw [greenZeroKernel_left c h]
  ring

/-- The source Wronskian identity cancels the apparent critical denominator
EXACTLY on the upper branch of the actual original mean. -/
theorem interiorGreenMean_right {c : ℝ} (hd : criticality c ≠ 0) {t s : ℝ} (h : s ≤ t) :
    interiorGreenMean c t s = radialW t - radialW s + (t - s) * radialW s * radialW t := by
  unfold interiorGreenMean
  rw [greenZeroKernel_right c h, ← sub_div, radial_difference_identity, mul_div_cancel_left₀ _ hd]


/-- Actual hyperbolic products tend to one at the common far-height scale. -/
theorem radialW_product_sub_one_bound {a t s : ℝ} (ht : a ≤ t) (hs : a ≤ s) :
    |radialW s * radialW t - 1| ≤ 4 * Real.exp (-2 * a) := by
  have he_t : Real.exp (-2 * t) ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr (by linarith)
  have he_s : Real.exp (-2 * s) ≤ Real.exp (-2 * a) := Real.exp_le_exp.mpr (by linarith)
  have hw := radialW_abs_le_one s
  calc
    _ = |radialW s * (radialW t - 1) + (radialW s - 1)| := by congr 1; ring
    _ ≤ |radialW s * (radialW t - 1)| + |radialW s - 1| := abs_add_le _ _
    _ = |radialW s| * |1 - radialW t| + |1 - radialW s| := by rw [abs_mul, abs_sub_comm (radialW t) 1, abs_sub_comm (radialW s) 1]
    _ ≤ |1 - radialW t| + |1 - radialW s| := by nlinarith [abs_nonneg (1 - radialW t)]
    _ ≤ 4 * Real.exp (-2 * a) := by nlinarith [one_sub_radialW_exp_bound t, one_sub_radialW_exp_bound s]


/-- Actual full native two-point decomposition, retaining the original
coefficient remainder and valid also at equal heights off the angular pole.
The angle hypothesis merely selects a representative of the native phase. -/
theorem interiorCylinderPoleField_eq_mean_log_remainder {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (p : InteriorCylinderPole c)
    (q : {q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) // q ≠ p.1})
    (phi : ℝ) (hphi : (q.1.2 : Real.Angle) - (p.1.2 : Real.Angle) = (phi : Real.Angle)) :
    interiorCylinderPoleField c p q =
      interiorGreenMean c q.1.1 p.1.1 + dampedLogKernel |(q.1.1 : ℝ) - p.1.1| phi +
        dampedLogKernel ((q.1.1 : ℝ) + p.1.1 - 2 * Real.artanh c) phi +
        2 * ∑' k : ℕ, greenFourierRemainder c (k + 1) q.1.1 p.1.1 *
          Real.cos (((k + 1 : ℕ) : ℝ) * phi) := by
  have hregular := halfCylinder_ne_pole_separation p.1 q.1 q.2
  rw [hphi] at hregular
  rw [interiorCylinderPoleField_eq_mean_add_nonzero, hphi,
    greenAngleNonzeroSum_coe_log_decomposition hc hc1 q.1.1.2 p.1.1.2 hregular]
  ring


end SteklovLean.Realization.Finite


