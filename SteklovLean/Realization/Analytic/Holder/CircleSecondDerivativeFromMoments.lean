module

public import SteklovLean.Realization.Analytic.Holder.CircleParametricSynthesis
public import SteklovLean.Realization.Analytic.Holder.CircleWeakSecond
public import SteklovLean.Realization.Analytic.Holder.CircleZeroMeanPrimitive
public import SteklovLean.Realization.Analytic.NeckCircleDerivativeFromMoments

@[expose] public section

/-! Reconstruct genuine angular second derivatives of continuous circle
functions from their actual normalized moments and a continuous Hessian. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Neck
local instance localInstance_58fb4848_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circleMap_eq_doublePrimitive_of_second_moments
    (F H : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0)
    (hH : (∫ θ, H θ ∂AddCircle.haarAddCircle)=0)
    (hm : ∀ (sine : Bool) (n : ℕ), 0<n →
      continuousAngularMomentCLM sine (n : ℤ) H =
        -(n : ℝ)^2*continuousAngularMomentCLM sine (n : ℤ) F) :
    F = zeroMeanCirclePrimitive (zeroMeanCirclePrimitive H hH)
      (zeroMeanCirclePrimitive_mean H hH) := by
  let P := zeroMeanCirclePrimitive H hH
  let Q := zeroMeanCirclePrimitive P (zeroMeanCirclePrimitive_mean H hH)
  apply circleMap_eq_of_moments
  intro sine n
  cases n with
  | zero =>
    have hQ := zeroMeanCirclePrimitive_mean P (zeroMeanCirclePrimitive_mean H hH)
    change (∫ θ, Q θ ∂AddCircle.haarAddCircle)=0 at hQ
    change angularMoment (2*Real.pi) F sine 0=angularMoment (2*Real.pi) Q sine 0
    cases sine <;> simp only [angularMoment,realAngularMode,Bool.false_eq_true,
      ite_false,ite_true,circleCosine,circleSine,fourier_zero,Complex.one_re,
      Complex.one_im,one_mul,zero_mul,integral_zero]
    exact hF.trans hQ.symm
  | succ k =>
    have h := angularMoment_second_coordinate_derivative Q P H
      (hasDerivAt_zeroMeanCirclePrimitive P (zeroMeanCirclePrimitive_mean H hH))
      (hasDerivAt_zeroMeanCirclePrimitive H hH) sine (k.succ : ℤ)
    change continuousAngularMomentCLM sine (k.succ : ℤ) H =
      -(((k.succ : ℕ) : ℤ) : ℝ)^2*continuousAngularMomentCLM sine (k.succ : ℤ) Q at h
    rw [hm sine k.succ (by omega)] at h
    simp only [Int.cast_natCast] at h
    exact mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 (by positivity))) h

theorem hasDerivAt_circleMap_of_second_moments
    (F H : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0)
    (hH : (∫ θ, H θ ∂AddCircle.haarAddCircle)=0)
    (hm : ∀ (sine : Bool) (n : ℕ), 0<n →
      continuousAngularMomentCLM sine (n : ℤ) H =
        -(n : ℝ)^2*continuousAngularMomentCLM sine (n : ℤ) F) (x : ℝ) :
    HasDerivAt (fun y : ℝ => F (y : AddCircle (2*Real.pi)))
      (zeroMeanCirclePrimitive H hH (x : AddCircle (2*Real.pi))) x := by
  rw [circleMap_eq_doublePrimitive_of_second_moments F H hF hH hm]
  exact hasDerivAt_zeroMeanCirclePrimitive _ _ x

theorem circleMap_second_deriv_of_moments
    (F H : C(AddCircle (2*Real.pi),ℝ))
    (hF : (∫ θ, F θ ∂AddCircle.haarAddCircle)=0)
    (hH : (∫ θ, H θ ∂AddCircle.haarAddCircle)=0)
    (hm : ∀ (sine : Bool) (n : ℕ), 0<n →
      continuousAngularMomentCLM sine (n : ℤ) H =
        -(n : ℝ)^2*continuousAngularMomentCLM sine (n : ℤ) F) (x : ℝ) :
    deriv (deriv (fun y : ℝ => F (y : AddCircle (2*Real.pi)))) x =
      H (x : AddCircle (2*Real.pi)) := by
  have he : deriv (fun y : ℝ => F (y : AddCircle (2*Real.pi))) =
      fun y : ℝ => zeroMeanCirclePrimitive H hH (y : AddCircle (2*Real.pi)) :=
    funext (fun y => (hasDerivAt_circleMap_of_second_moments F H hF hH hm y).deriv)
  rw [he]
  exact (hasDerivAt_zeroMeanCirclePrimitive H hH x).deriv


end Steklov.Realization.Analytic.Holder
