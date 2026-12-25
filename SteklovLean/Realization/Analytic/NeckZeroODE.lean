module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import SteklovLean.Realization.Analytic.NeckZeroKernel

@[expose] public section

/-!
# Rotational neck Jacobi equation

Exact scalar ODE computations for the fields used at realization source lines
1630–1640. The coordinate is the real cylinder variable σ, and the operator is
∂²σ + 2 sech²σ (the zero angular mode of the normalized catenoid Jacobi operator).
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

/-- `sech² σ`, written polynomially in tanh for the derivative calculations. -/
def neckPotential (σ : ℝ) : ℝ := 1 - zeroField σ ^ 2

/-- First derivative of the rotational field. -/
theorem hasDerivAt_zeroField (σ : ℝ) : HasDerivAt zeroField (neckPotential σ) σ := by
  have h := (Real.hasDerivAt_sinh σ).div (Real.hasDerivAt_cosh σ) (Real.cosh_pos σ).ne'
  have hf : zeroField = Real.sinh / Real.cosh := by
    funext x
    exact Real.tanh_eq_sinh_div_cosh x
  rw [hf]
  apply h.congr_deriv
  dsimp [neckPotential, zeroField]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem neckPotential_eq_sech_sq (σ : ℝ) :
    neckPotential σ = (Real.cosh σ)⁻¹ ^ 2 := by
  dsimp [neckPotential, zeroField]
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos σ).ne'
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq σ]

theorem hasDerivAt_neckPotential (σ : ℝ) :
    HasDerivAt neckPotential (-2 * zeroField σ * neckPotential σ) σ := by
  apply ((hasDerivAt_const σ (1 : ℝ)).sub ((hasDerivAt_zeroField σ).pow 2)).congr_deriv
  ring

/-- First derivative of Z♯. -/
def sharpDerivative (σ : ℝ) : ℝ := zeroField σ + σ * neckPotential σ

theorem hasDerivAt_sharpField (σ : ℝ) : HasDerivAt sharpField (sharpDerivative σ) σ := by
  apply (((hasDerivAt_id σ).mul (hasDerivAt_zeroField σ)).sub_const 1).congr_deriv
  dsimp [sharpDerivative]
  ring

/-- Second derivative of Z♯, in the Jacobi equation's form. -/
theorem hasDerivAt_sharpDerivative (σ : ℝ) :
    HasDerivAt sharpDerivative (-2 * neckPotential σ * sharpField σ) σ := by
  apply ((hasDerivAt_zeroField σ).add
    ((hasDerivAt_id σ).mul (hasDerivAt_neckPotential σ))).congr_deriv
  dsimp [sharpField, zeroField, neckPotential]
  ring

/-- The order of fields agrees with the sign of zeroKernel in the article. -/
theorem zero_wronskian (σ : ℝ) :
    zeroField σ * sharpDerivative σ - neckPotential σ * sharpField σ = 1 := by
  dsimp [sharpDerivative, sharpField, neckPotential, zeroField]
  ring

/-- Zero angular mode of the normalized Jacobi operator on the real cylinder. -/
def zeroJacobi (u : ℝ → ℝ) (σ : ℝ) : ℝ :=
  deriv (deriv u) σ + 2 * neckPotential σ * u σ


end Steklov.Realization.Analytic.Neck
