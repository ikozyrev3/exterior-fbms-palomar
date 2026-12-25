module

public import Mathlib.Analysis.PSeries
public import SteklovLean.Realization.Analytic.Holder.CircleIntegrationByParts
public import SteklovLean.Realization.Analytic.Holder.CircleMoments

@[expose] public section

/-! # Actual first angular integration by parts in real moments
The frequency signs follow from the normalized Fourier differentiation
formula. No weak derivative assumption is used.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_a23b2584_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angularMoment_first_coordinate_derivative
    (f₀ f₁ : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun y : ℝ => f₀ (y : AddCircle (2 * Real.pi)))
      (f₁ (t : AddCircle (2 * Real.pi))) t) (sine : Bool) (n : ℤ) :
    angularMoment (2 * Real.pi) f₁ sine n =
      if sine then -(n : ℝ) * angularMoment (2 * Real.pi) f₀ false n
      else (n : ℝ) * angularMoment (2 * Real.pi) f₀ true n := by
  let F : C(AddCircle (2 * Real.pi), ℝ) →L[ℝ] C(AddCircle (2 * Real.pi), ℂ) :=
    ContinuousLinearMap.compLeftContinuous ℝ (AddCircle (2 * Real.pi)) Complex.ofRealCLM
  have hd' (t : ℝ) : HasDerivAt (fun y : ℝ => F f₀ (y : AddCircle (2 * Real.pi)))
      (F f₁ (t : AddCircle (2 * Real.pi))) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
  have heq := fourierCoeff_coordinate_derivative (2 * Real.pi) (F f₀).continuous (F f₁).continuous hd' n
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ) = Complex.I * (n : ℂ) := by
    push_cast
    field_simp
  rw [hc] at heq
  rw [angularMoment_fourierCoeff (2 * Real.pi) f₁.continuous,
    angularMoment_fourierCoeff (2 * Real.pi) f₀.continuous,
    angularMoment_fourierCoeff (2 * Real.pi) f₀.continuous]
  change (if sine then -(fourierCoeff (F f₁) n).im else (fourierCoeff (F f₁) n).re) =
    if sine then -(n : ℝ) * (fourierCoeff (F f₀) n).re else (n : ℝ) * (-(fourierCoeff (F f₀) n).im)
  rw [heq]
  cases sine <;> simp [Complex.mul_re, Complex.mul_im]

end Steklov.Realization.Analytic.Holder
