module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonKernel
public import SteklovLean.Realization.Analytic.Holder.CircleProjection
import all Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-! # Exact Fourier moments of the actual normalized Poisson kernel
The polynomial Poisson formula supplies the moments, rather than a prescribed
Fourier multiplier or a formal kernel series.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Complex
local instance localInstance_dbdea280_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem normalized_complex_circleIntegral_eq_circleAverage (F : ℂ → ℂ) :
    (∫ θ : AddCircle (2 * Real.pi), F (fourier 1 θ) ∂AddCircle.haarAddCircle) =
      Real.circleAverage F 0 1 := by
  rw [AddCircle.integral_haarAddCircle, Real.circleAverage,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [unit_fourier_eq_circleMap]

theorem unit_fourier_pow (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    (fourier 1 θ : ℂ)^n = fourier (n : ℤ) θ := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, fourier_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, fourier_add]

theorem integral_circlePoissonKernel_fourier_nat {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∫ θ : AddCircle (2 * Real.pi), (circlePoissonKernel r θ : ℂ) * fourier (n : ℤ) θ
      ∂AddCircle.haarAddCircle) = (r : ℂ)^n := by
  have hw : (r : ℂ) ∈ Metric.ball 0 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hp : DiffContOnCl ℂ (fun z : ℂ => z^n) (Metric.ball 0 1) := (differentiable_id.pow n).diffContOnCl
  have h := hp.circleAverage_poissonKernel_smul hw
  calc
    _ = ∫ θ : AddCircle (2 * Real.pi), (poissonKernel 0 (r : ℂ) (fourier 1 θ) : ℂ) * (fourier 1 θ)^n
        ∂AddCircle.haarAddCircle := by simp only [unit_fourier_pow, circlePoissonKernel]
    _ = Real.circleAverage (fun z : ℂ => (poissonKernel 0 (r : ℂ) z : ℂ) * z^n) 0 1 :=
      by simpa only [] using! (normalized_complex_circleIntegral_eq_circleAverage
        (fun z : ℂ => (poissonKernel 0 (r : ℂ) z : ℂ) * z^n))
    _ = _ := by simpa only [Pi.smul_apply, Algebra.smul_def] using! h

theorem integral_circlePoissonKernel_cosine {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∫ θ : AddCircle (2 * Real.pi), circlePoissonKernel r θ * circleCosine (2 * Real.pi) (n : ℤ) θ
      ∂AddCircle.haarAddCircle) = r^n := by
  have hi : Integrable (fun θ : AddCircle (2 * Real.pi) => (circlePoissonKernel r θ : ℂ) * fourier (n : ℤ) θ)
      AddCircle.haarAddCircle :=
    ((Complex.continuous_ofReal.comp (continuous_circlePoissonKernel hr0 hr1)).mul (map_continuous (fourier _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : (∫ θ : AddCircle (2 * Real.pi), ((circlePoissonKernel r θ : ℂ) * fourier (n : ℤ) θ).re
      ∂AddCircle.haarAddCircle) = ((r : ℂ)^n).re := by
    calc
      _ = (∫ θ : AddCircle (2 * Real.pi), (circlePoissonKernel r θ : ℂ) * fourier (n : ℤ) θ
          ∂AddCircle.haarAddCircle).re := integral_re hi
      _ = _ := congrArg Complex.re (integral_circlePoissonKernel_fourier_nat hr0 hr1 n)
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_pow, circleCosine] using! h

theorem integral_circlePoissonKernel_sine {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∫ θ : AddCircle (2 * Real.pi), circlePoissonKernel r θ * circleSine (2 * Real.pi) (n : ℤ) θ
      ∂AddCircle.haarAddCircle) = 0 := by
  have hi : Integrable (fun θ : AddCircle (2 * Real.pi) => (circlePoissonKernel r θ : ℂ) * fourier (n : ℤ) θ)
      AddCircle.haarAddCircle :=
    ((Complex.continuous_ofReal.comp (continuous_circlePoissonKernel hr0 hr1)).mul (map_continuous (fourier _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : (∫ θ : AddCircle (2 * Real.pi), ((circlePoissonKernel r θ : ℂ) * fourier (n : ℤ) θ).im
      ∂AddCircle.haarAddCircle) = ((r : ℂ)^n).im := by
    calc
      _ = (∫ θ : AddCircle (2 * Real.pi), (circlePoissonKernel r θ : ℂ) * fourier (n : ℤ) θ
          ∂AddCircle.haarAddCircle).im := integral_im hi
      _ = _ := congrArg Complex.im (integral_circlePoissonKernel_fourier_nat hr0 hr1 n)
  simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    ← Complex.ofReal_pow, Complex.ofReal_im, circleSine] using! h

end Steklov.Realization.Analytic.Holder
