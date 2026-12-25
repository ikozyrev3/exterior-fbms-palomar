module

public import SteklovLean.Realization.Analytic.NeckCircleDerivativeFromMoments
public import SteklovLean.Realization.Analytic.NeckCircleTranslationMoments

@[expose] public section

/-! Genuine angular differentiation from actual normalized Fourier compatibility. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_77aeda3b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circleTranslation_moment_compatibility (F G : C(AddCircle (2*Real.pi),ℝ))
    (h : ∀ (sine : Bool) (n : ℕ), continuousAngularMomentCLM sine (n : ℤ) G =
      (if sine then -(n : ℝ) else (n : ℝ))*continuousAngularMomentCLM (!sine) (n : ℤ) F)
    (a : ℝ) (sine : Bool) (n : ℕ) :
    continuousAngularMomentCLM sine (n : ℤ) (circleTranslationCurve G a) =
      (if sine then -(n : ℝ) else (n : ℝ))*
        continuousAngularMomentCLM (!sine) (n : ℤ) (circleTranslationCurve F a) := by
  rw [circleTranslationCurve_moment,circleTranslationCurve_moment]
  have h0 := h false n
  have h1 := h true n
  simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at h0 h1
  rw [h0,h1]
  cases sine <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem hasDerivAt_circleTranslationCurve_of_moments (F G : C(AddCircle (2*Real.pi),ℝ))
    (h : ∀ (sine : Bool) (n : ℕ), continuousAngularMomentCLM sine (n : ℤ) G =
      (if sine then -(n : ℝ) else (n : ℝ))*continuousAngularMomentCLM (!sine) (n : ℤ) F) (a : ℝ) :
    HasDerivAt (circleTranslationCurve F) (circleTranslationCurve G a) a := by
  apply hasDerivAt_circleMap_of_momentDerivatives
    (show a ∈ Set.Ioo (a-1) (a+1) by constructor <;> linarith)
    (circleTranslationCurve F) (circleTranslationCurve G) (continuous_circleTranslationCurve G)
  intro x _ sine n
  rw [circleTranslation_moment_compatibility F G h]
  simpa only [Int.cast_natCast] using hasDerivAt_circleTranslationMoment F sine (n : ℤ) x

theorem hasDerivAt_circleLift_of_moments (F G : C(AddCircle (2*Real.pi),ℝ))
    (h : ∀ (sine : Bool) (n : ℕ), continuousAngularMomentCLM sine (n : ℤ) G =
      (if sine then -(n : ℝ) else (n : ℝ))*continuousAngularMomentCLM (!sine) (n : ℤ) F) (a : ℝ) :
    HasDerivAt (fun x : ℝ => F (x : AddCircle (2*Real.pi))) (G (a : AddCircle (2*Real.pi))) a := by
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ 0
  have hd := L.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_circleTranslationCurve_of_moments F G h a)
  change HasDerivAt (fun x : ℝ => F (0+(x : AddCircle (2*Real.pi)))) (G (0+(a : AddCircle (2*Real.pi)))) a at hd
  simpa only [zero_add] using hd

end Steklov.Realization.Analytic.Neck
