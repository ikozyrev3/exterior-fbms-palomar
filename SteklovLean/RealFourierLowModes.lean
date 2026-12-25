module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

/-! The genuine low Fourier sum of a real circle function. -/
noncomputable section
open Complex
open scoped ComplexConjugate
namespace SteklovLean.RealFourierLowModes


/-- The actual first Fourier basis function is the usual trigonometric wave. -/
theorem first_basis (θ : ℝ) :
    @fourier (2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (θ : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
    push_cast
    field_simp
  simp only [Int.cast_one]
  rw [he, Complex.exp_mul_I]
  simp


end SteklovLean.RealFourierLowModes


