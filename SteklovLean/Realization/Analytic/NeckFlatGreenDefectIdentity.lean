module

public import SteklovLean.Realization.Analytic.NeckExponentialTailTranslation
public import SteklovLean.Realization.Analytic.NeckWholeLineFlatGreen

@[expose] public section

/-! Source-difference integrals are actual derivatives of the whole-line Green solution. -/
noncomputable section
open scoped BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Set MeasureTheory

def flatRightDefect (k : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  ∫ d in Ioi (0 : ℝ), k * Real.exp ((-k)*d) * (q s-q (s+d))

def flatLeftDefect (k : ℝ) (q : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  ∫ d in Ioi (0 : ℝ), k * Real.exp ((-k)*d) * (q s-q (s-d))

theorem flatRightDefect_eq {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    flatRightDefect k q s = q s-k*expRightTail k q s := by
  have hi := integrableOn_exp_mul_Ioi (show -k < 0 by linarith) (0 : ℝ)
  have hj := integrableOn_exp_shifted_right hk q s
  unfold flatRightDefect
  simp_rw [mul_sub, mul_assoc]
  rw [integral_sub ((hi.mul_const (q s)).const_mul k) (hj.const_mul k),
    integral_const_mul,integral_mul_const, integral_const_mul,
    integral_exp_mul_Ioi (show -k < 0 by linarith), ← expRightTail_eq_shifted]
  simp only [mul_zero,Real.exp_zero]
  field_simp

theorem flatLeftDefect_eq {k : ℝ} (hk : 0 < k) (q : ℝ →ᵇ ℝ) (s : ℝ) :
    flatLeftDefect k q s = q s-k*expLeftTail k q s := by
  have hi := integrableOn_exp_mul_Ioi (show -k < 0 by linarith) (0 : ℝ)
  have hj := integrableOn_exp_shifted_left hk q s
  unfold flatLeftDefect
  simp_rw [mul_sub, mul_assoc]
  rw [integral_sub ((hi.mul_const (q s)).const_mul k) (hj.const_mul k),
    integral_const_mul,integral_mul_const, integral_const_mul,
    integral_exp_mul_Ioi (show -k < 0 by linarith), ← expLeftTail_eq_shifted]
  simp only [mul_zero,Real.exp_zero]
  field_simp

theorem second_deriv_wholeLineFlatGreen_eq_defects {k : ℝ} (hk : 0 < k)
    (q : ℝ →ᵇ ℝ) (s : ℝ) :
    deriv (deriv (wholeLineFlatGreen k q)) s =
      (flatRightDefect k q s+flatLeftDefect k q s)/2 := by
  have h := wholeLineFlatGreen_equation hk q s
  rw [flatRightDefect_eq hk,flatLeftDefect_eq hk]
  change deriv (deriv (wholeLineFlatGreen k q)) s -
    k^2 * (-(expRightTail k q s+expLeftTail k q s)/(2*k)) = q s at h
  field_simp at h ⊢
  nlinarith only [h]


end Steklov.Realization.Analytic.Neck
