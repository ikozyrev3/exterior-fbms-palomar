module

public import SteklovLean.Realization.Analytic.FilledFirstRobinField
public import SteklovLean.Realization.Analytic.FilledZeroPrimitiveSolution
public import SteklovLean.Realization.Analytic.NeckHigherODE

@[expose] public section

/-! Actual classical first-mode Robin solutions from finite primitives.
The scalar J is free here; its Green-integral normalization is a separate step. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Neck

def filledFirstPrimitiveSolution (c a J : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(firstField t*(∫ s in a..t, filledFirstRobin c a s*q s)+
    filledFirstRobin c a t*(J-∫ s in a..t, firstField s*q s))/(filledFirstDenominator c a)

def filledFirstPrimitiveDerivative (c a J : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(firstDerivative t*(∫ s in a..t, filledFirstRobin c a s*q s)+
    filledFirstRobinDerivative c a t*(J-∫ s in a..t, firstField s*q s))/(filledFirstDenominator c a)

theorem continuous_filledFirstRobin (c a : ℝ) : Continuous (filledFirstRobin c a) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_filledFirstRobin c a t).continuousAt)

theorem continuous_filledFirstDecaying : Continuous firstField :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_firstField t).continuousAt)

theorem hasDerivAt_filledFirstPrimitiveSolution (c a J : ℝ) {q : ℝ → ℝ}
    (hq : Continuous q) (t : ℝ) :
    HasDerivAt (filledFirstPrimitiveSolution c a J q)
      (filledFirstPrimitiveDerivative c a J q t) t := by
  have hP := filled_primitive_derivative ((continuous_filledFirstRobin c a).mul hq) a t
  have hQ := (filled_primitive_derivative ((continuous_filledFirstDecaying).mul hq) a t).const_sub J
  apply (((((hasDerivAt_firstField t).mul hP).add
    ((hasDerivAt_filledFirstRobin c a t).mul hQ)).neg).div_const (filledFirstDenominator c a)).congr_deriv
  unfold filledFirstPrimitiveDerivative
  simp only [Pi.mul_apply]
  ring

theorem hasDerivAt_filledFirstPrimitiveDerivative {c a : ℝ} (hn : filledFirstDenominator c a≠0) (J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (filledFirstPrimitiveDerivative c a J q)
      (q t+(1-2*neckPotential t)*filledFirstPrimitiveSolution c a J q t) t := by
  have hP := filled_primitive_derivative ((continuous_filledFirstRobin c a).mul hq) a t
  have hQ := (filled_primitive_derivative ((continuous_filledFirstDecaying).mul hq) a t).const_sub J
  apply (((((hasDerivAt_firstDerivative t).mul hP).add
    ((hasDerivAt_filledFirstRobinDerivative c a t).mul hQ)).neg).div_const (filledFirstDenominator c a)).congr_deriv
  unfold filledFirstPrimitiveSolution
  simp only [Pi.mul_apply]
  field_simp [hn]
  nlinarith only [congrArg (fun z : ℝ => z*q t) (filledFirstRobin_wronskian c a t)]

theorem modeJacobi_filledFirstPrimitiveSolution {c a : ℝ} (hn : filledFirstDenominator c a≠0) (J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    modeJacobi 1 (filledFirstPrimitiveSolution c a J q) t=q t := by
  have he : deriv (filledFirstPrimitiveSolution c a J q)=filledFirstPrimitiveDerivative c a J q :=
    funext (fun x => (hasDerivAt_filledFirstPrimitiveSolution c a J hq x).deriv)
  rw [modeJacobi,he,(hasDerivAt_filledFirstPrimitiveDerivative hn J hq t).deriv]
  ring

theorem filledFirstPrimitiveSolution_robin (c a J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) :
    deriv (filledFirstPrimitiveSolution c a J q) a-c*filledFirstPrimitiveSolution c a J q a=0 := by
  rw [(hasDerivAt_filledFirstPrimitiveSolution c a J hq a).deriv]
  unfold filledFirstPrimitiveDerivative filledFirstPrimitiveSolution
  simp only [intervalIntegral.integral_same,mul_zero,zero_add,sub_zero]
  rw [filledFirstRobin_boundary_value,filledFirstRobin_boundary_derivative]
  ring

theorem contDiff_two_filledFirstPrimitiveSolution {c a : ℝ} (hn : filledFirstDenominator c a≠0) (J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) :
    ContDiff ℝ 2 (filledFirstPrimitiveSolution c a J q) := by
  have he : deriv (filledFirstPrimitiveSolution c a J q)=filledFirstPrimitiveDerivative c a J q :=
    funext (fun x => (hasDerivAt_filledFirstPrimitiveSolution c a J hq x).deriv)
  have hdd : deriv (filledFirstPrimitiveDerivative c a J q)=
      fun x => q x+(1-2*neckPotential x)*filledFirstPrimitiveSolution c a J q x :=
    funext (fun x => (hasDerivAt_filledFirstPrimitiveDerivative hn J hq x).deriv)
  have hu : Continuous (filledFirstPrimitiveSolution c a J q) :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_filledFirstPrimitiveSolution c a J hq x).continuousAt)
  have hv : Continuous neckPotential :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_neckPotential x).continuousAt)
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_filledFirstPrimitiveSolution c a J hq x).differentiableAt,by simp,?_⟩
  rw [he,contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_filledFirstPrimitiveDerivative hn J hq x).differentiableAt,?_⟩
  rw [hdd]
  exact hq.add ((continuous_const.sub (continuous_const.mul hv)).mul hu)

end Steklov.Realization.Analytic
