module

public import SteklovLean.Realization.Analytic.Holder.CircleProjection

@[expose] public section

/-! # Real angular moments and normalized complex Fourier readings
These identities apply to every continuous real circle function; they do not
require a Hölder-space instance for the reconstructed height.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
variable (T : ℝ) [Fact (0 < T)]

def realAngularMode (sine : Bool) (n : ℤ) (θ : AddCircle T) : ℝ :=
  if sine then circleSine T n θ else circleCosine T n θ

def angularMoment (f : AddCircle T → ℝ) (sine : Bool) (n : ℤ) : ℝ :=
  ∫ θ, realAngularMode T sine n θ * f θ ∂AddCircle.haarAddCircle

theorem angularMoment_fourierCoeff {f : AddCircle T → ℝ} (hf : Continuous f) (sine : Bool) (n : ℤ) :
    angularMoment T f sine n = if sine then
      -(fourierCoeff (fun θ => (f θ : ℂ)) n).im else (fourierCoeff (fun θ => (f θ : ℂ)) n).re := by
  have hc : Continuous (fun θ => (f θ : ℂ)) := Complex.continuous_ofReal.comp hf
  have hi := (hc.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle)
    (HasCompactSupport.of_compactSpace _)).fourier_smul (-n)
  cases sine
  · have h : (∫ θ, (fourier (-n) θ * (f θ : ℂ)).re ∂AddCircle.haarAddCircle) =
        (fourierCoeff (fun θ => (f θ : ℂ)) n).re := integral_re hi
    simpa only [angularMoment, realAngularMode, Bool.false_eq_true, ite_false, circleCosine,
      fourier_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h
  · have h : (∫ θ, (fourier (-n) θ * (f θ : ℂ)).im ∂AddCircle.haarAddCircle) =
        (fourierCoeff (fun θ => (f θ : ℂ)) n).im := integral_im hi
    simp only [fourier_neg, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, neg_mul, integral_neg] at h
    change (∫ θ, (fourier n θ).im * f θ ∂AddCircle.haarAddCircle) =
      -(fourierCoeff (fun θ => (f θ : ℂ)) n).im
    linarith only [h]


/-- Moving a scalar longitudinal test factor outside the actual angular integral. -/
theorem circle_integral_mul_mode (f : AddCircle T → ℝ) (c : ℝ) (sine : Bool) (n : ℤ) :
    (∫ θ, f θ * (c * realAngularMode T sine n θ) ∂AddCircle.haarAddCircle) =
      angularMoment T f sine n * c := by
  unfold angularMoment
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with θ
  ring

end Steklov.Realization.Analytic.Holder
