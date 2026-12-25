module

public import SteklovLean.Realization.Finite.GreenFourierProjection
public import SteklovLean.Realization.Finite.PoleAngularMean

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology Distributions
namespace SteklovLean.Realization.Finite

/-- Literal source operator ∂t²+∂θ²+2/cosh²(t), on angular pullbacks.
Both second derivatives are actual scalar derivatives, not mode labels. -/
def cylinderJacobi (u : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ :=
  deriv (deriv (fun r => u r θ)) t + deriv (deriv (u t)) θ +
    (2 / Real.cosh t ^ 2) * u t θ

theorem scaled_cosine_deriv (a : ℝ) :
    deriv (fun θ : ℝ => Real.cos (a * θ)) = fun θ => -a * Real.sin (a * θ) := by
  funext θ
  convert ((Real.hasDerivAt_cos (a * θ)).comp θ ((hasDerivAt_id θ).const_mul a)).deriv using 1 <;> first | rfl | ring

theorem scaled_sine_deriv (a : ℝ) :
    deriv (fun θ : ℝ => Real.sin (a * θ)) = fun θ => a * Real.cos (a * θ) := by
  funext θ
  convert ((Real.hasDerivAt_sin (a * θ)).comp θ ((hasDerivAt_id θ).const_mul a)).deriv using 1 <;> first | rfl | ring

theorem scaled_cosine_second_deriv (a θ : ℝ) :
    deriv (deriv (fun x : ℝ => Real.cos (a * x))) θ = -a ^ 2 * Real.cos (a * θ) := by
  rw [scaled_cosine_deriv, deriv_const_mul_field, scaled_sine_deriv]
  ring

theorem scaled_sine_second_deriv (a θ : ℝ) :
    deriv (deriv (fun x : ℝ => Real.sin (a * x))) θ = -a ^ 2 * Real.sin (a * θ) := by
  rw [scaled_sine_deriv, deriv_const_mul_field, scaled_cosine_deriv]
  ring

/-- Actual derivative separation for every real frequency and radial
function. The target L_a is not assumed as a premise. -/
theorem cylinderJacobi_cosine_separation (a : ℝ) (ψ : ℝ → ℝ) (t θ : ℝ) :
    cylinderJacobi (fun r φ => ψ r * Real.cos (a * φ)) t θ =
      fourierJacobi a ψ t * Real.cos (a * θ) := by
  dsimp only [cylinderJacobi]
  rw [deriv_mul_const_field', deriv_mul_const_field,
    deriv_const_mul_field', deriv_const_mul_field, scaled_cosine_second_deriv]
  dsimp only [fourierJacobi, radialJacobi]
  ring

theorem cylinderJacobi_sine_separation (a : ℝ) (ψ : ℝ → ℝ) (t θ : ℝ) :
    cylinderJacobi (fun r φ => ψ r * Real.sin (a * φ)) t θ =
      fourierJacobi a ψ t * Real.sin (a * θ) := by
  dsimp only [cylinderJacobi]
  rw [deriv_mul_const_field', deriv_mul_const_field,
    deriv_const_mul_field', deriv_const_mul_field, scaled_sine_second_deriv]
  dsimp only [fourierJacobi, radialJacobi]
  ring


/-- Projection of the COMPLETE I_p evaluated on its native circle carrier.
The zero-mode subtraction integrates to zero against positive cosines. -/
theorem interiorCylinderPoleField_cosine_projection {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (t : Ici (Real.artanh c)) (hne : (t : ℝ) ≠ p.1.1) (n : ℕ) :
    (∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * φ)) =
      2 * Real.pi * robinGreenCoefficient c (n + 1) t p.1.1 := by
  have he : (fun φ : ℝ => interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ)) =
      fun φ : ℝ => (robinGreenCoefficient c 0 t p.1.1 - radialW p.1.1 * upsilon c t / criticality c) +
        greenAngleNonzeroSum c t p.1.1 (φ : Real.Angle) := by
    funext φ
    dsimp only [interiorCylinderPoleField, poleAngularSlice]
    congr 1
    congr 1
    change (p.1.2 : AddCircle (2 * Real.pi)) + (φ : AddCircle (2 * Real.pi)) - p.1.2 = (φ : Real.Angle)
    abel
  have hcos : Continuous (fun φ : ℝ => Real.cos (((n + 1 : ℕ) : ℝ) * φ)) := by fun_prop
  have hzero : IntervalIntegrable (fun φ : ℝ =>
      (robinGreenCoefficient c 0 t p.1.1 - radialW p.1.1 * upsilon c t / criticality c) *
        Real.cos (((n + 1 : ℕ) : ℝ) * φ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcos).intervalIntegrable _ _
  have hsum : IntervalIntegrable (fun φ : ℝ => greenAngleNonzeroSum c t p.1.1 (φ : Real.Angle) *
      Real.cos (((n + 1 : ℕ) : ℝ) * φ)) volume 0 (2 * Real.pi) :=
    ((greenAngleNonzeroSum_continuous_real hc hc1 t.2 p.1.1.2 hne).mul hcos).intervalIntegrable _ _
  conv_lhs =>
    arg 1
    ext φ
    rw [congrFun he φ, add_mul]
  rw [intervalIntegral.integral_add hzero hsum, intervalIntegral.integral_const_mul,
    positive_cosine_full_turn_integral, mul_zero, zero_add,
    greenAngleNonzeroSum_cosine_projection hc hc1 t.2 p.1.1.2 hne]

/-- Actual complete field paired with the literal 2D operator, at every
physical radial level distinct from the pole level. -/
theorem interiorCylinderPoleField_cosine_operator_pairing {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (t : Ici (Real.artanh c)) (hne : (t : ℝ) ≠ p.1.1)
    (n : ℕ) (ψ : ℝ → ℝ) :
    (∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ) *
        cylinderJacobi (fun r θ => ψ r * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) t φ) =
      (2 * Real.pi) * (robinGreenCoefficient c (n + 1) t p.1.1 *
        fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t) := by
  simp_rw [cylinderJacobi_cosine_separation]
  have he : (fun φ : ℝ => interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ) *
      (fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t * Real.cos (((n + 1 : ℕ) : ℝ) * φ))) = fun φ : ℝ =>
        (interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ) *
          Real.cos (((n + 1 : ℕ) : ℝ) * φ)) * fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t := by
    funext φ
    ring
  rw [he, intervalIntegral.integral_mul_const, interiorCylinderPoleField_cosine_projection hc hc1]
  ring

end SteklovLean.Realization.Finite


