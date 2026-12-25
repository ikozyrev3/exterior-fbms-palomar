module

public import SteklovLean.Realization.Analytic.NeckExponentialTailTranslation
public import SteklovLean.Realization.Analytic.NeckWholeLineFlatGreen

@[expose] public section

/-! Exact evaluation of the genuine antisymmetric left-right exponential source integral. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Set MeasureTheory

theorem mixedTailIntegral_eq_GreenFirst {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (c s : ℝ) :
    (∫ d in Ioi (0 : ℝ), c*Real.exp ((-k)*d)*(q (s-d)-q (s+d))/2) =
      c*wholeLineFlatGreenFirst k q s := by
  have he : (fun d => c*Real.exp ((-k)*d)*(q (s-d)-q (s+d))/2) =
      fun d => (c/2)*(Real.exp ((-k)*d)*q (s-d)-Real.exp ((-k)*d)*q (s+d)) := by
    funext d
    ring
  rw [he,integral_const_mul,integral_sub (integrableOn_exp_shifted_left hk q s)
    (integrableOn_exp_shifted_right hk q s),← expLeftTail_eq_shifted,← expRightTail_eq_shifted]
  unfold wholeLineFlatGreenFirst
  ring

end Steklov.Realization.Analytic.Neck
