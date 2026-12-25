module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import SteklovLean.Realization.Analytic.Holder.CircleFourierDecay
public import SteklovLean.Realization.Analytic.Holder.CircleParametricSynthesis
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonMoments

@[expose] public section

/-! # Actual Poisson convolution of individual real harmonic modes -/
open scoped ComplexConjugate
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Complex
local instance localInstance_4ffb79f5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem fourier_argument_sub (n : ℤ) (x y : AddCircle (2 * Real.pi)) :
    fourier n (x - y) = fourier n x * conj (fourier n y) := by
  rw [sub_eq_add_neg, fourier_argument_add]
  congr 1
  change (AddCircle.toCircle (n • (-y)) : ℂ) = _
  rw [smul_neg]
  exact fourier_neg'

theorem circleCosine_sub (n : ℤ) (x y : AddCircle (2 * Real.pi)) :
    circleCosine (2 * Real.pi) n (x - y) =
      circleCosine (2 * Real.pi) n x * circleCosine (2 * Real.pi) n y +
      circleSine (2 * Real.pi) n x * circleSine (2 * Real.pi) n y := by
  unfold circleCosine circleSine
  rw [fourier_argument_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem circleSine_sub (n : ℤ) (x y : AddCircle (2 * Real.pi)) :
    circleSine (2 * Real.pi) n (x - y) =
      circleSine (2 * Real.pi) n x * circleCosine (2 * Real.pi) n y -
      circleCosine (2 * Real.pi) n x * circleSine (2 * Real.pi) n y := by
  unfold circleCosine circleSine
  rw [fourier_argument_sub]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem poisson_convolution_cosine {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ)
    (x : AddCircle (2 * Real.pi)) :
    (∫ y, circlePoissonKernel r y * circleCosine (2 * Real.pi) (n : ℤ) (x - y) ∂AddCircle.haarAddCircle) =
      r^n * circleCosine (2 * Real.pi) (n : ℤ) x := by
  have hiC := ((continuous_circlePoissonKernel hr0 hr1).mul (continuous_circleCosine (2 * Real.pi) (n : ℤ))).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hiS := ((continuous_circlePoissonKernel hr0 hr1).mul (continuous_circleSine (2 * Real.pi) (n : ℤ))).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  simp_rw [circleCosine_sub]
  have he (y : AddCircle (2 * Real.pi)) : circlePoissonKernel r y *
      (circleCosine (2 * Real.pi) (n : ℤ) x * circleCosine (2 * Real.pi) (n : ℤ) y +
      circleSine (2 * Real.pi) (n : ℤ) x * circleSine (2 * Real.pi) (n : ℤ) y) =
      circleCosine (2 * Real.pi) (n : ℤ) x * (circlePoissonKernel r y * circleCosine (2 * Real.pi) (n : ℤ) y) +
      circleSine (2 * Real.pi) (n : ℤ) x * (circlePoissonKernel r y * circleSine (2 * Real.pi) (n : ℤ) y) := by ring
  simp_rw [he]
  calc
    _ = (∫ y, circleCosine (2 * Real.pi) (n : ℤ) x * (circlePoissonKernel r y * circleCosine (2 * Real.pi) (n : ℤ) y) ∂AddCircle.haarAddCircle) +
        (∫ y, circleSine (2 * Real.pi) (n : ℤ) x * (circlePoissonKernel r y * circleSine (2 * Real.pi) (n : ℤ) y) ∂AddCircle.haarAddCircle) :=
      integral_add (hiC.const_mul _) (hiS.const_mul _)
    _ = circleCosine (2 * Real.pi) (n : ℤ) x * (∫ y, circlePoissonKernel r y * circleCosine (2 * Real.pi) (n : ℤ) y ∂AddCircle.haarAddCircle) +
        circleSine (2 * Real.pi) (n : ℤ) x * (∫ y, circlePoissonKernel r y * circleSine (2 * Real.pi) (n : ℤ) y ∂AddCircle.haarAddCircle) :=
      congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _)
    _ = _ := by rw [integral_circlePoissonKernel_cosine hr0 hr1, integral_circlePoissonKernel_sine hr0 hr1]; ring

theorem poisson_convolution_sine {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ)
    (x : AddCircle (2 * Real.pi)) :
    (∫ y, circlePoissonKernel r y * circleSine (2 * Real.pi) (n : ℤ) (x - y) ∂AddCircle.haarAddCircle) =
      r^n * circleSine (2 * Real.pi) (n : ℤ) x := by
  have hiC := ((continuous_circlePoissonKernel hr0 hr1).mul (continuous_circleCosine (2 * Real.pi) (n : ℤ))).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hiS := ((continuous_circlePoissonKernel hr0 hr1).mul (continuous_circleSine (2 * Real.pi) (n : ℤ))).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  simp_rw [circleSine_sub]
  have he (y : AddCircle (2 * Real.pi)) : circlePoissonKernel r y *
      (circleSine (2 * Real.pi) (n : ℤ) x * circleCosine (2 * Real.pi) (n : ℤ) y -
      circleCosine (2 * Real.pi) (n : ℤ) x * circleSine (2 * Real.pi) (n : ℤ) y) =
      circleSine (2 * Real.pi) (n : ℤ) x * (circlePoissonKernel r y * circleCosine (2 * Real.pi) (n : ℤ) y) -
      circleCosine (2 * Real.pi) (n : ℤ) x * (circlePoissonKernel r y * circleSine (2 * Real.pi) (n : ℤ) y) := by ring
  simp_rw [he]
  calc
    _ = (∫ y, circleSine (2 * Real.pi) (n : ℤ) x * (circlePoissonKernel r y * circleCosine (2 * Real.pi) (n : ℤ) y) ∂AddCircle.haarAddCircle) -
        (∫ y, circleCosine (2 * Real.pi) (n : ℤ) x * (circlePoissonKernel r y * circleSine (2 * Real.pi) (n : ℤ) y) ∂AddCircle.haarAddCircle) :=
      integral_sub (hiC.const_mul _) (hiS.const_mul _)
    _ = circleSine (2 * Real.pi) (n : ℤ) x * (∫ y, circlePoissonKernel r y * circleCosine (2 * Real.pi) (n : ℤ) y ∂AddCircle.haarAddCircle) -
        circleCosine (2 * Real.pi) (n : ℤ) x * (∫ y, circlePoissonKernel r y * circleSine (2 * Real.pi) (n : ℤ) y ∂AddCircle.haarAddCircle) :=
      congrArg₂ (· - ·) (integral_const_mul _ _) (integral_const_mul _ _)
    _ = _ := by rw [integral_circlePoissonKernel_cosine hr0 hr1, integral_circlePoissonKernel_sine hr0 hr1]; ring

end Steklov.Realization.Analytic.Holder
