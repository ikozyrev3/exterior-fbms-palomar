module

public import SteklovLean.Realization.Analytic.FilledHigherRobinField
public import SteklovLean.Realization.Analytic.FilledZeroPrimitiveSolution

@[expose] public section

/-! Actual classical higher-mode Robin solutions from finite primitives.
The scalar J is free here; its Green-integral normalization is a separate step. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Neck

def filledHigherPrimitiveSolution (k c d a J : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(filledModeDecaying k a t*(∫ s in a..t, filledModeRobin k c d a s*q s)+
    filledModeRobin k c d a t*(J-∫ s in a..t, filledModeDecaying k a s*q s))/(2*k*(k^2-1))

def filledHigherPrimitiveDerivative (k c d a J : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(filledModeDecayingDerivative k a t*(∫ s in a..t, filledModeRobin k c d a s*q s)+
    filledModeRobinDerivative k c d a t*(J-∫ s in a..t, filledModeDecaying k a s*q s))/(2*k*(k^2-1))

theorem continuous_filledModeRobin (k c d a : ℝ) : Continuous (filledModeRobin k c d a) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_filledModeRobin k c d a t).continuousAt)

theorem continuous_filledModeDecaying (k a : ℝ) : Continuous (filledModeDecaying k a) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_filledModeDecaying k a t).continuousAt)

theorem hasDerivAt_filledHigherPrimitiveSolution (k c d a J : ℝ) {q : ℝ → ℝ}
    (hq : Continuous q) (t : ℝ) :
    HasDerivAt (filledHigherPrimitiveSolution k c d a J q)
      (filledHigherPrimitiveDerivative k c d a J q t) t := by
  have hP := filled_primitive_derivative ((continuous_filledModeRobin k c d a).mul hq) a t
  have hQ := (filled_primitive_derivative ((continuous_filledModeDecaying k a).mul hq) a t).const_sub J
  apply (((((hasDerivAt_filledModeDecaying k a t).mul hP).add
    ((hasDerivAt_filledModeRobin k c d a t).mul hQ)).neg).div_const (2*k*(k^2-1))).congr_deriv
  unfold filledHigherPrimitiveDerivative
  simp only [Pi.mul_apply]
  ring

theorem hasDerivAt_filledHigherPrimitiveDerivative {k : ℝ} (hk : 2≤k) (c d a J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (filledHigherPrimitiveDerivative k c d a J q)
      (q t+(k^2-2*neckPotential t)*filledHigherPrimitiveSolution k c d a J q t) t := by
  have hP := filled_primitive_derivative ((continuous_filledModeRobin k c d a).mul hq) a t
  have hQ := (filled_primitive_derivative ((continuous_filledModeDecaying k a).mul hq) a t).const_sub J
  apply (((((hasDerivAt_filledModeDecayingDerivative k a t).mul hP).add
    ((hasDerivAt_filledModeRobinDerivative k c d a t).mul hQ)).neg).div_const (2*k*(k^2-1))).congr_deriv
  unfold filledHigherPrimitiveSolution
  simp only [Pi.mul_apply]
  have hkne : k≠0 := by linarith
  have hsne : k^2-1≠0 := by nlinarith only [hk,sq_nonneg (k-2)]
  field_simp [hkne,hsne]
  nlinarith only [congrArg (fun z : ℝ => z*q t) (filledModeRobin_wronskian k c d a t)]


theorem filledHigherPrimitiveSolution_robin {k c d a : ℝ} (hk : 2≤k) (hc : 1/2≤c) (hd : d≤1/2)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2) (J : ℝ)
    {q : ℝ → ℝ} (hq : Continuous q) :
    deriv (filledHigherPrimitiveSolution k c d a J q) a-c*filledHigherPrimitiveSolution k c d a J q a=0 := by
  rw [(hasDerivAt_filledHigherPrimitiveSolution k c d a J hq a).deriv]
  unfold filledHigherPrimitiveDerivative filledHigherPrimitiveSolution
  simp only [intervalIntegral.integral_same,mul_zero,zero_add,sub_zero]
  calc
    _ = -(filledModeRobinDerivative k c d a a-c*filledModeRobin k c d a a)*J/(2*k*(k^2-1)) := by ring
    _ = 0 := by rw [filledModeRobin_robin (by linarith : 1≤k) hc hd hw hcritical]; simp


end Steklov.Realization.Analytic
