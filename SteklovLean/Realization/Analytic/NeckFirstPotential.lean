module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SteklovLean.Realization.Analytic.NeckFirstProjection

@[expose] public section

/-!
# First-mode variation of parameters with a left-tail primitive

The actual nested integral at realization lines 1641–1646. The source is
continuous on ℝ, with its sech-weighted integrability stated explicitly for
the tail identities. This establishes the classical equation, not yet the
uniform boundedness or the collar-source construction.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

def firstLeftTail (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ t in Set.Iic σ, firstField t * q t

def firstRightTail (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ t in Set.Ioi σ, firstField t * q t

/-- A primitive based at the waist, equal to the left tail for integrable sources. -/
def firstPrimitive (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  firstLeftTail q 0 + ∫ t in (0 : ℝ)..σ, firstField t * q t

theorem firstPrimitive_eq_leftTail {q : ℝ → ℝ}
    (hq : MeasureTheory.Integrable (fun t => firstField t * q t)) (σ : ℝ) :
    firstPrimitive q σ = firstLeftTail q σ := by
  have h := intervalIntegral.integral_Iic_sub_Iic
    (hq.integrableOn : MeasureTheory.IntegrableOn (fun t => firstField t * q t) (Set.Iic (0 : ℝ)))
    (hq.integrableOn : MeasureTheory.IntegrableOn (fun t => firstField t * q t) (Set.Iic σ))
  dsimp [firstPrimitive, firstLeftTail] at *
  linarith

theorem firstLeftTail_add_rightTail {q : ℝ → ℝ}
    (hq : MeasureTheory.Integrable (fun t => firstField t * q t)) (σ : ℝ) :
    firstLeftTail q σ + firstRightTail q σ = firstPairing q :=
  intervalIntegral.integral_Iic_add_Ioi hq.integrableOn hq.integrableOn

/-- Compatibility cancels the growing tail on the positive end. -/
theorem firstPrimitive_eq_neg_rightTail {q : ℝ → ℝ}
    (hq : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hzero : firstPairing q = 0) (σ : ℝ) :
    firstPrimitive q σ = -firstRightTail q σ := by
  rw [firstPrimitive_eq_leftTail hq]
  have h := firstLeftTail_add_rightTail hq σ
  rw [hzero] at h
  linarith

theorem continuous_firstField : Continuous firstField :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_firstField x).continuousAt

theorem hasDerivAt_firstPrimitive {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (firstPrimitive q) (firstField σ * q σ) σ := by
  have hc := continuous_firstField.mul hq
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

def firstOuterPrimitive (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..σ, Real.cosh t ^ 2 * firstPrimitive q t

/-- The article writes the factor cosh² as (y₁ᶜᵃᵗ)⁻². -/
def firstPotential (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  firstField σ * firstOuterPrimitive q σ

def firstPotentialDerivative (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  firstDerivative σ * firstOuterPrimitive q σ + Real.cosh σ * firstPrimitive q σ

theorem firstField_mul_cosh (σ : ℝ) : firstField σ * Real.cosh σ = 1 := by
  dsimp [firstField]
  exact inv_mul_cancel₀ (Real.cosh_pos σ).ne'

theorem hasDerivAt_firstOuterPrimitive {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (firstOuterPrimitive q) (Real.cosh σ ^ 2 * firstPrimitive q σ) σ := by
  have hc : Continuous (fun t => Real.cosh t ^ 2 * firstPrimitive q t) :=
    (Real.continuous_cosh.pow 2).mul
      (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_firstPrimitive hq x).continuousAt)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem hasDerivAt_firstPotential {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (firstPotential q) (firstPotentialDerivative q σ) σ := by
  apply ((hasDerivAt_firstField σ).mul (hasDerivAt_firstOuterPrimitive hq σ)).congr_deriv
  dsimp [firstPotentialDerivative]
  have h := firstField_mul_cosh σ
  nlinarith [congrArg (fun x : ℝ => x * Real.cosh σ * firstPrimitive q σ) h]

theorem hasDerivAt_firstPotentialDerivative {q : ℝ → ℝ} (hq : Continuous q) (σ : ℝ) :
    HasDerivAt (firstPotentialDerivative q)
      (q σ + (1 - 2 * neckPotential σ) * firstPotential q σ) σ := by
  apply (((hasDerivAt_firstDerivative σ).mul (hasDerivAt_firstOuterPrimitive hq σ)).add
    ((Real.hasDerivAt_cosh σ).mul (hasDerivAt_firstPrimitive hq σ))).congr_deriv
  dsimp [firstPotential, firstDerivative, zeroField, firstField]
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos σ).ne'
  field_simp
  ring


@[simp] theorem firstPotential_waist (q : ℝ → ℝ) : firstPotential q 0 = 0 := by
  simp [firstPotential, firstOuterPrimitive]

/-- Fix the waist gauge by adding the normalized decaying homogeneous field. -/
def gaugedFirstPotential (q : ℝ → ℝ) (g σ : ℝ) : ℝ :=
  firstPotential q σ + g * firstField σ

theorem hasDerivAt_gaugedFirstPotential {q : ℝ → ℝ} (hq : Continuous q) (g σ : ℝ) :
    HasDerivAt (gaugedFirstPotential q g)
      (firstPotentialDerivative q σ + g * firstDerivative σ) σ :=
  (hasDerivAt_firstPotential hq σ).add ((hasDerivAt_firstField σ).const_mul g)

theorem firstJacobi_gaugedFirstPotential {q : ℝ → ℝ} (hq : Continuous q) (g σ : ℝ) :
    firstJacobi (gaugedFirstPotential q g) σ = q σ := by
  have hd : deriv (gaugedFirstPotential q g) = fun x =>
      firstPotentialDerivative q x + g * firstDerivative x :=
    funext fun x => (hasDerivAt_gaugedFirstPotential hq g x).deriv
  have hdd := (hasDerivAt_firstPotentialDerivative hq σ).add
    ((hasDerivAt_firstDerivative σ).const_mul g)
  have hdd' : deriv (fun x => firstPotentialDerivative q x + g * firstDerivative x) σ =
      q σ + (1 - 2 * neckPotential σ) * firstPotential q σ +
        g * ((1 - 2 * neckPotential σ) * firstField σ) := hdd.deriv
  simp only [firstJacobi, hd, hdd', gaugedFirstPotential]
  ring

@[simp] theorem gaugedFirstPotential_waist (q : ℝ → ℝ) (g : ℝ) :
    gaugedFirstPotential q g 0 = g := by simp [gaugedFirstPotential]

end Steklov.Realization.Analytic.Neck
