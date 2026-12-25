module

public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Analytic.Holder.CircleIntegrationByParts

@[expose] public section

/-! # Absolute and uniform Fourier synthesis from actual two derivatives
The summability required for test approximation is derived from regularity of
the test, never imposed on the original Hölder right-hand side.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Complex
local instance localInstance_9b9a5724_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Actual second coordinate derivatives force quadratic coefficient decay. -/
theorem unitCircle_fourierCoeff_second_derivative
    (f g h : C(AddCircle (2 * Real.pi), ℂ))
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : AddCircle (2 * Real.pi)))
      (g (x : AddCircle (2 * Real.pi))) x)
    (he : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g (y : AddCircle (2 * Real.pi)))
      (h (x : AddCircle (2 * Real.pi))) x) (n : ℤ) :
    fourierCoeff h n = -(n : ℂ) ^ 2 * fourierCoeff f n := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : 2 * (Real.pi : ℂ) * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) := by
    push_cast
    field_simp
  simpa only [hc] using fourierCoeff_coordinate_second_derivative (2 * Real.pi)
    f.continuous g.continuous h.continuous hd he n


end Steklov.Realization.Analytic.Holder
