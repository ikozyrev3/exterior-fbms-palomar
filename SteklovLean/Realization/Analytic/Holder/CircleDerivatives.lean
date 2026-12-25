module

public import SteklovLean.Realization.Analytic.Holder.CircleProjection

@[expose] public section

/-! # Coordinate derivatives of the actual real circle Fourier modes
The period factors are derived from Mathlib's character derivative. On the
model circle of length 2π they reduce to the integer frequencies.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
variable (T : ℝ)

theorem hasDerivAt_circleCosine (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => circleCosine T n (y : AddCircle T))
      (-(2 * Real.pi * (n : ℝ) / T) * circleSine T n (x : AddCircle T)) x := by
  have hd := hasDerivAt_fourier T n x
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ) =
      ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq] at hd
  simpa [Function.comp_def, circleCosine, circleSine, Complex.mul_re, Complex.mul_im] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd

theorem hasDerivAt_circleSine (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => circleSine T n (y : AddCircle T))
      ((2 * Real.pi * (n : ℝ) / T) * circleCosine T n (x : AddCircle T)) x := by
  have hd := hasDerivAt_fourier T n x
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ) =
      ((2 * Real.pi * (n : ℝ) / T : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq] at hd
  simpa [Function.comp_def, circleCosine, circleSine, Complex.mul_re, Complex.mul_im] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd

end Steklov.Realization.Analytic.Holder

namespace Steklov.Realization.Analytic.Neck
open Holder

theorem hasDerivAt_unitCircleCosine (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => circleCosine (2 * Real.pi) n (y : AddCircle (2 * Real.pi)))
      (-(n : ℝ) * circleSine (2 * Real.pi) n (x : AddCircle (2 * Real.pi))) x := by
  have h := hasDerivAt_circleCosine (2 * Real.pi) n x
  have heq : 2 * Real.pi * (n : ℝ) / (2 * Real.pi) = (n : ℝ) := by field_simp
  simpa only [heq] using h

theorem hasDerivAt_unitCircleSine (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => circleSine (2 * Real.pi) n (y : AddCircle (2 * Real.pi)))
      ((n : ℝ) * circleCosine (2 * Real.pi) n (x : AddCircle (2 * Real.pi))) x := by
  have h := hasDerivAt_circleSine (2 * Real.pi) n x
  have heq : 2 * Real.pi * (n : ℝ) / (2 * Real.pi) = (n : ℝ) := by field_simp
  simpa only [heq] using h

end Steklov.Realization.Analytic.Neck
