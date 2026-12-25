module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.LogarithmicPoleSmoothCorrection

@[expose] public section

/-! Smoothness of the original regularized Green field on physical end
windows away from its pole. The statement is about the article's actual
Fourier regular part and its native-cylinder lift. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite


/-- A zero of the actual normalized sinh divided difference would force its
complex exponential to be one. Thus pole avoidance gives nonvanishing on
every angular lift, not only on a chosen fundamental strip. -/
theorem poleSinch_ne_zero_of_exp_ne_one (z : ℂ)
    (hz : Complex.exp z ≠ 1) : poleSinch (z / 2) ≠ 0 := by
  intro hzero
  have hsinh : Complex.sinh (z / 2) = 0 := by
    have hm := poleSinch_mul (z / 2)
    rw [hzero, mul_zero] at hm
    exact hm.symm
  obtain ⟨k, hk⟩ := (complex_sinh_eq_zero_iff (z / 2)).mp hsinh
  have hform : z = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      z = (z / 2) * 2 := by ring
      _ = (((k : ℂ) * (Real.pi : ℂ)) * Complex.I) * 2 := by rw [hk]
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  have hexp : Complex.exp z = 1 := by
    rw [hform]
    exact Complex.exp_int_mul_two_pi_mul_I k
  exact hz hexp


/-- The source-target complex off-diagonal condition is equivalent to
nonvanishing of the exponential of the relative displacement. -/
theorem relativeComplexPoints_displacement_exp_ne_one
    (t s θ : ℝ)
    (hne : Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I) ≠ Complex.exp (s : ℂ)) :
    Complex.exp (((t - s : ℝ) : ℂ) + (θ : ℂ) * Complex.I) ≠ 1 := by
  intro hzero
  apply hne
  have hcoord : ((t - s : ℝ) : ℂ) + (θ : ℂ) * Complex.I =
      ((t : ℂ) + (θ : ℂ) * Complex.I) - (s : ℂ) := by
    push_cast
    ring
  rw [hcoord, Complex.exp_sub] at hzero
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero (s : ℂ))).mp hzero


end SteklovLean.Realization.Finite


