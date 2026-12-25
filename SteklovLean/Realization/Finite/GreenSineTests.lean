module

public import SteklovLean.Realization.Finite.CylinderJacobiTests

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology Distributions
namespace SteklovLean.Realization.Finite

/-- Evenness of the COMPLETE native-angle source sum. -/
theorem greenAngleNonzeroSum_neg (c t s : ℝ) (θ : Real.Angle) :
    greenAngleNonzeroSum c t s (-θ) = greenAngleNonzeroSum c t s θ := by
  apply tsum_congr
  intro k
  rw [smul_neg, Real.Angle.cos_neg]

theorem greenAngleNonzeroSum_full_turn_reflection (c t s φ : ℝ) :
    greenAngleNonzeroSum c t s ((2 * Real.pi - φ : ℝ) : Real.Angle) =
      greenAngleNonzeroSum c t s (φ : Real.Angle) := by
  rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub, greenAngleNonzeroSum_neg]

/-- The full source sum has zero sine projection by reflection of the
actual full-turn integral. No finite Fourier truncation is used. -/
theorem greenAngleNonzeroSum_sine_projection (c t s : ℝ) (n : ℕ) :
    (∫ φ : ℝ in 0..2 * Real.pi, greenAngleNonzeroSum c t s (φ : Real.Angle) *
      Real.sin (((n + 1 : ℕ) : ℝ) * φ)) = 0 := by
  let f : ℝ → ℝ := fun φ => greenAngleNonzeroSum c t s (φ : Real.Angle) *
    Real.sin (((n + 1 : ℕ) : ℝ) * φ)
  have he : (fun φ : ℝ => f (2 * Real.pi - φ)) = fun φ : ℝ => -f φ := by
    funext φ
    dsimp only [f]
    rw [greenAngleNonzeroSum_full_turn_reflection, mul_sub, Real.sin_nat_mul_two_pi_sub]
    ring
  have hi := intervalIntegral.integral_comp_sub_left f (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
  rw [sub_self, sub_zero, he, intervalIntegral.integral_neg] at hi
  change (∫ φ : ℝ in 0..2 * Real.pi, f φ) = 0
  linarith

theorem positive_sine_full_turn_integral (n : ℕ) :
    (∫ φ : ℝ in 0..2 * Real.pi, Real.sin (((n + 1 : ℕ) : ℝ) * φ)) = 0 := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.sin hn, integral_sin]
  simp only [mul_zero, Real.cos_zero, Real.cos_nat_mul_two_pi, sub_self, smul_zero]


/-- Zero sine projection of the COMPLETE actual native-cylinder I_p. -/
theorem interiorCylinderPoleField_sine_projection {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (t : Ici (Real.artanh c)) (hne : (t : ℝ) ≠ p.1.1) (n : ℕ) :
    (∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ) *
        Real.sin (((n + 1 : ℕ) : ℝ) * φ)) =
      0 := by
  have he : (fun φ : ℝ => interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ)) =
      fun φ : ℝ => (robinGreenCoefficient c 0 t p.1.1 - radialW p.1.1 * upsilon c t / criticality c) +
        greenAngleNonzeroSum c t p.1.1 (φ : Real.Angle) := by
    funext φ
    dsimp only [interiorCylinderPoleField, poleAngularSlice]
    congr 1
    congr 1
    change (p.1.2 : AddCircle (2 * Real.pi)) + (φ : AddCircle (2 * Real.pi)) - p.1.2 = (φ : Real.Angle)
    abel
  have hsin : Continuous (fun φ : ℝ => Real.sin (((n + 1 : ℕ) : ℝ) * φ)) := by fun_prop
  have hzero : IntervalIntegrable (fun φ : ℝ =>
      (robinGreenCoefficient c 0 t p.1.1 - radialW p.1.1 * upsilon c t / criticality c) *
        Real.sin (((n + 1 : ℕ) : ℝ) * φ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hsin).intervalIntegrable _ _
  have hsum : IntervalIntegrable (fun φ : ℝ => greenAngleNonzeroSum c t p.1.1 (φ : Real.Angle) *
      Real.sin (((n + 1 : ℕ) : ℝ) * φ)) volume 0 (2 * Real.pi) :=
    ((greenAngleNonzeroSum_continuous_real hc hc1 t.2 p.1.1.2 hne).mul hsin).intervalIntegrable _ _
  conv_lhs =>
    arg 1
    ext φ
    rw [congrFun he φ, add_mul]
  rw [intervalIntegral.integral_add hzero hsum, intervalIntegral.integral_const_mul,
    positive_sine_full_turn_integral, mul_zero, zero_add,
    greenAngleNonzeroSum_sine_projection]


/-- The complete actual source I_p has zero angular pairing with the
literal 2D operator on every separated positive sine test. -/
theorem interiorCylinderPoleField_sine_operator_pairing {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (t : Ici (Real.artanh c)) (hne : (t : ℝ) ≠ p.1.1)
    (n : ℕ) (ψ : ℝ → ℝ) :
    (∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ) *
        cylinderJacobi (fun r θ => ψ r * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) t φ) = 0 := by
  simp_rw [cylinderJacobi_sine_separation]
  have he : (fun φ : ℝ => interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ) *
      (fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t * Real.sin (((n + 1 : ℕ) : ℝ) * φ))) = fun φ : ℝ =>
        (interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ) *
          Real.sin (((n + 1 : ℕ) : ℝ) * φ)) * fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t := by
    funext φ
    ring
  rw [he, intervalIntegral.integral_mul_const, interiorCylinderPoleField_sine_projection hc hc1, zero_mul]

end SteklovLean.Realization.Finite


