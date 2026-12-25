module

public import SteklovLean.Realization.Analytic.NeckZeroODE

@[expose] public section

/-!
# First angular mode of the model neck

The two exact fields at realization source lines 1631–1632, their Wronskian
and the scalar operator ∂²σ + 2 sech²σ − 1. This is the first Fourier mode,
not an assertion of a full source inverse or of the neck trace estimate.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

/-- Decaying first-mode field y₁ᶜᵃᵗ. -/
def firstField (σ : ℝ) : ℝ := (Real.cosh σ)⁻¹

/-- Growing odd first-mode field ỹ₁ᶜᵃᵗ. -/
def firstGrowing (σ : ℝ) : ℝ := Real.sinh σ + σ * firstField σ

def firstDerivative (σ : ℝ) : ℝ := -zeroField σ * firstField σ

def firstGrowingDerivative (σ : ℝ) : ℝ :=
  Real.cosh σ + firstField σ + σ * firstDerivative σ

theorem firstField_pos (σ : ℝ) : 0 < firstField σ := inv_pos.mpr (Real.cosh_pos σ)

@[simp] theorem firstField_waist : firstField 0 = 1 := by simp [firstField]
@[simp] theorem firstGrowing_waist : firstGrowing 0 = 0 := by simp [firstGrowing]

theorem hasDerivAt_firstField (σ : ℝ) : HasDerivAt firstField (firstDerivative σ) σ := by
  apply ((Real.hasDerivAt_cosh σ).inv (Real.cosh_pos σ).ne').congr_deriv
  dsimp [firstDerivative, firstField, zeroField]
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

theorem hasDerivAt_firstDerivative (σ : ℝ) :
    HasDerivAt firstDerivative ((1 - 2 * neckPotential σ) * firstField σ) σ := by
  apply (((hasDerivAt_zeroField σ).neg).mul (hasDerivAt_firstField σ)).congr_deriv
  dsimp [firstDerivative, neckPotential]
  ring

theorem hasDerivAt_firstGrowing (σ : ℝ) :
    HasDerivAt firstGrowing (firstGrowingDerivative σ) σ := by
  apply ((Real.hasDerivAt_sinh σ).add
    ((hasDerivAt_id σ).mul (hasDerivAt_firstField σ))).congr_deriv
  dsimp [firstGrowingDerivative]
  ring

/-- The identity that cancels the growing field's residual. -/
theorem neckPotential_mul_sinh (σ : ℝ) :
    neckPotential σ * Real.sinh σ = zeroField σ * firstField σ := by
  rw [neckPotential_eq_sech_sq]
  dsimp [firstField, zeroField]
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

theorem hasDerivAt_firstGrowingDerivative (σ : ℝ) :
    HasDerivAt firstGrowingDerivative ((1 - 2 * neckPotential σ) * firstGrowing σ) σ := by
  apply (((Real.hasDerivAt_cosh σ).add (hasDerivAt_firstField σ)).add
    ((hasDerivAt_id σ).mul (hasDerivAt_firstDerivative σ))).congr_deriv
  dsimp [firstGrowing, firstDerivative]
  nlinarith [neckPotential_mul_sinh σ]

/-- Wronskian two, with the order stated in the article. -/
theorem first_wronskian (σ : ℝ) :
    firstField σ * firstGrowingDerivative σ - firstDerivative σ * firstGrowing σ = 2 := by
  dsimp [firstField, firstGrowing, firstGrowingDerivative, firstDerivative, zeroField]
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos σ).ne'
  field_simp
  nlinarith [congrArg (fun x : ℝ => Real.cosh σ * x) (Real.cosh_sq_sub_sinh_sq σ)]

/-- First angular Fourier mode of the normalized catenoid Jacobi operator. -/
def firstJacobi (u : ℝ → ℝ) (σ : ℝ) : ℝ :=
  deriv (deriv u) σ + (2 * neckPotential σ - 1) * u σ


end Steklov.Realization.Analytic.Neck
