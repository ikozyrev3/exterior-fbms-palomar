module

public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! Actual translated continuous-circle curves and their differentiated normalized moments. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_2a352807_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleTranslationCurve (F : C(AddCircle (2*Real.pi),ℝ)) (a : ℝ) : C(AddCircle (2*Real.pi),ℝ) :=
  ⟨fun θ => F (θ+(a : AddCircle (2*Real.pi))),F.continuous.comp (continuous_id.add continuous_const)⟩

theorem continuous_circleTranslationCurve (F : C(AddCircle (2*Real.pi),ℝ)) :
    Continuous (circleTranslationCurve F) := by
  let H : C(ℝ × AddCircle (2*Real.pi),ℝ) :=
    ⟨fun p => F (p.2+(p.1 : AddCircle (2*Real.pi))),by fun_prop⟩
  exact H.curry.continuous

theorem circleTranslationCurve_moment (F : C(AddCircle (2*Real.pi),ℝ))
    (a : ℝ) (sine : Bool) (n : ℤ) :
    continuousAngularMomentCLM sine n (circleTranslationCurve F a) =
      if sine then
        circleCosine (2*Real.pi) n (a : AddCircle (2*Real.pi))*continuousAngularMomentCLM true n F -
          circleSine (2*Real.pi) n (a : AddCircle (2*Real.pi))*continuousAngularMomentCLM false n F
      else
        circleCosine (2*Real.pi) n (a : AddCircle (2*Real.pi))*continuousAngularMomentCLM false n F +
          circleSine (2*Real.pi) n (a : AddCircle (2*Real.pi))*continuousAngularMomentCLM true n F := by
  change angularMoment (2*Real.pi) (circleTranslationCurve F a) sine n = _
  rw [angularMoment_fourierCoeff _ (circleTranslationCurve F a).continuous]
  change (if sine then -(fourierCoeff (fun θ => (F (θ+(a : AddCircle (2*Real.pi))) : ℂ)) n).im else
    (fourierCoeff (fun θ => (F (θ+(a : AddCircle (2*Real.pi))) : ℂ)) n).re) = _
  rw [circle_fourierCoeff_translate (2*Real.pi) (fun θ => (F θ : ℂ))
    (a : AddCircle (2*Real.pi)) n]
  have h0 := angularMoment_fourierCoeff (2*Real.pi) F.continuous false n
  have h1 := angularMoment_fourierCoeff (2*Real.pi) F.continuous true n
  change continuousAngularMomentCLM false n F = _ at h0
  change continuousAngularMomentCLM true n F = _ at h1
  rw [h0,h1]
  cases sine <;> simp only [Bool.false_eq_true,ite_false,ite_true,Complex.mul_re,Complex.mul_im,
    circleCosine,circleSine] <;> ring

theorem hasDerivAt_circleTranslationMoment (F : C(AddCircle (2*Real.pi),ℝ))
    (sine : Bool) (n : ℤ) (a : ℝ) :
    HasDerivAt (fun x => continuousAngularMomentCLM sine n (circleTranslationCurve F x))
      ((if sine then -(n : ℝ) else (n : ℝ))*
        continuousAngularMomentCLM (!sine) n (circleTranslationCurve F a)) a := by
  have h0 := hasDerivAt_unitCircleCosine n a
  have h1 := hasDerivAt_unitCircleSine n a
  cases sine
  · have he : (fun x => continuousAngularMomentCLM false n (circleTranslationCurve F x)) =
        fun x : ℝ => circleCosine (2*Real.pi) n (x : AddCircle (2*Real.pi))*continuousAngularMomentCLM false n F +
          circleSine (2*Real.pi) n (x : AddCircle (2*Real.pi))*continuousAngularMomentCLM true n F := by
      funext x
      exact circleTranslationCurve_moment F x false n
    rw [he]
    apply ((h0.mul_const _).add (h1.mul_const _)).congr_deriv
    rw [circleTranslationCurve_moment]
    simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
    ring
  · have he : (fun x => continuousAngularMomentCLM true n (circleTranslationCurve F x)) =
        fun x : ℝ => circleCosine (2*Real.pi) n (x : AddCircle (2*Real.pi))*continuousAngularMomentCLM true n F -
          circleSine (2*Real.pi) n (x : AddCircle (2*Real.pi))*continuousAngularMomentCLM false n F := by
      funext x
      exact circleTranslationCurve_moment F x true n
    rw [he]
    apply ((h0.mul_const _).sub (h1.mul_const _)).congr_deriv
    rw [circleTranslationCurve_moment]
    simp only [Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    ring

end Steklov.Realization.Analytic.Neck
