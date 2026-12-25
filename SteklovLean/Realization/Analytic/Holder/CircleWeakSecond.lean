module

public import SteklovLean.Realization.Analytic.Holder.CircleOrthogonality
public import SteklovLean.Realization.Analytic.Holder.CircleSmoothSynthesis

@[expose] public section

/-! # Actual second angular integration by parts against real harmonic pairs
The test derivatives are actual lifted coordinate derivatives. The identity
is derived from Fourier differentiation, not supplied as a weak hypothesis.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory

theorem integral_realCirclePair_mul_function (T : ℝ) [Fact (0 < T)] (n : ℕ) (a b : ℝ)
    (f : C(AddCircle T, ℝ)) :
    (∫ θ, realCirclePair T n a b θ * f θ ∂AddCircle.haarAddCircle) =
      a * angularMoment T f false (n : ℤ) + b * angularMoment T f true (n : ℤ) := by
  have hc (sine : Bool) : Continuous (realAngularMode T sine (n : ℤ)) := by
    cases sine
    · exact continuous_circleCosine T _
    · exact continuous_circleSine T _
  have hi (e : ℝ) (sine : Bool) : Integrable (fun θ => f θ * (e * realAngularMode T sine (n : ℤ) θ))
      AddCircle.haarAddCircle :=
    (f.continuous.mul ((hc sine).const_mul e)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (θ : AddCircle T) : realCirclePair T n a b θ * f θ =
      f θ * (a * realAngularMode T false (n : ℤ) θ) + f θ * (b * realAngularMode T true (n : ℤ) θ) := by
    simp only [realCirclePair, realAngularMode, Bool.false_eq_true, ite_false, ite_true]
    ring
  simp_rw [heq]
  rw [integral_add (hi a false) (hi b true), circle_integral_mul_mode T f a false,
    circle_integral_mul_mode T f b true]
  ring

local instance localInstance_d7957017_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angularMoment_second_coordinate_derivative
    (f₀ f₁ f₂ : C(AddCircle (2 * Real.pi), ℝ))
    (h₀ : ∀ t : ℝ, HasDerivAt (fun y : ℝ => f₀ (y : AddCircle (2 * Real.pi)))
      (f₁ (t : AddCircle (2 * Real.pi))) t)
    (h₁ : ∀ t : ℝ, HasDerivAt (fun y : ℝ => f₁ (y : AddCircle (2 * Real.pi)))
      (f₂ (t : AddCircle (2 * Real.pi))) t) (sine : Bool) (n : ℤ) :
    angularMoment (2 * Real.pi) f₂ sine n = -(n : ℝ) ^ 2 * angularMoment (2 * Real.pi) f₀ sine n := by
  let F : C(AddCircle (2 * Real.pi), ℝ) →L[ℝ] C(AddCircle (2 * Real.pi), ℂ) :=
    ContinuousLinearMap.compLeftContinuous ℝ (AddCircle (2 * Real.pi)) Complex.ofRealCLM
  have hd₀ (t : ℝ) : HasDerivAt (fun y : ℝ => F f₀ (y : AddCircle (2 * Real.pi)))
      (F f₁ (t : AddCircle (2 * Real.pi))) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h₀ t)
  have hd₁ (t : ℝ) : HasDerivAt (fun y : ℝ => F f₁ (y : AddCircle (2 * Real.pi)))
      (F f₂ (t : AddCircle (2 * Real.pi))) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h₁ t)
  have heq := unitCircle_fourierCoeff_second_derivative (F f₀) (F f₁) (F f₂) hd₀ hd₁ n
  rw [angularMoment_fourierCoeff (2 * Real.pi) f₂.continuous,
    angularMoment_fourierCoeff (2 * Real.pi) f₀.continuous]
  change (if sine then -(fourierCoeff (F f₂) n).im else (fourierCoeff (F f₂) n).re) =
    -(n : ℝ) ^ 2 * (if sine then -(fourierCoeff (F f₀) n).im else (fourierCoeff (F f₀) n).re)
  rw [heq]
  cases sine <;> simp only [Bool.false_eq_true, ite_false, ite_true, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, pow_two, Complex.intCast_re, Complex.intCast_im, zero_mul,
    mul_zero, sub_zero] <;> ring

/-- Second angular Green identity for any real smooth test and a real mode pair. -/
theorem circle_pair_second_green (n : ℕ) (a b : ℝ)
    (f₀ f₁ f₂ : C(AddCircle (2 * Real.pi), ℝ))
    (h₀ : ∀ t : ℝ, HasDerivAt (fun y : ℝ => f₀ (y : AddCircle (2 * Real.pi)))
      (f₁ (t : AddCircle (2 * Real.pi))) t)
    (h₁ : ∀ t : ℝ, HasDerivAt (fun y : ℝ => f₁ (y : AddCircle (2 * Real.pi)))
      (f₂ (t : AddCircle (2 * Real.pi))) t) :
    (∫ θ, realCirclePair (2 * Real.pi) n a b θ * f₂ θ ∂AddCircle.haarAddCircle) =
      ∫ θ, realCirclePair (2 * Real.pi) n (-(n : ℝ) ^ 2 * a) (-(n : ℝ) ^ 2 * b) θ * f₀ θ
        ∂AddCircle.haarAddCircle := by
  rw [integral_realCirclePair_mul_function (2 * Real.pi) n a b f₂,
    integral_realCirclePair_mul_function (2 * Real.pi) n (-(n : ℝ) ^ 2 * a) (-(n : ℝ) ^ 2 * b) f₀,
    angularMoment_second_coordinate_derivative f₀ f₁ f₂ h₀ h₁ false (n : ℤ),
    angularMoment_second_coordinate_derivative f₀ f₁ f₂ h₀ h₁ true (n : ℤ)]
  simp only [Int.cast_natCast]
  ring

end Steklov.Realization.Analytic.Holder
