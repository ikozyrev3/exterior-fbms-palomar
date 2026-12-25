module

public import SteklovLean.Realization.Analytic.NeckFiniteZero

@[expose] public section

/-! # Linearity of the zero-mode kernel construction
The identities hold for the actual integral formula. No uniqueness or linear
inverse is assumed. Continuity supplies integrability for addition.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem continuous_zeroKernel_right (σ : ℝ) : Continuous (zeroKernel σ) := by
  have hZ : Continuous zeroField := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_zeroField t).continuousAt
  have hW : Continuous sharpField := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_sharpField t).continuousAt
  exact (continuous_const.mul hZ).sub (continuous_const.mul hW)

theorem finiteZeroSolution_add {S : ℝ} (hS : 0 ≤ S) {q r : Set.Icc (-S) S → ℝ}
    (hq : Continuous q) (hr : Continuous r) (σ : ℝ) :
    finiteZeroSolution hS (fun t => q t + r t) σ =
      finiteZeroSolution hS q σ + finiteZeroSolution hS r σ := by
  have hiq : IntervalIntegrable (fun t => zeroKernel σ t * extendNeckSource hS q t) MeasureTheory.volume 0 σ := ((continuous_zeroKernel_right σ).mul (continuous_extendNeckSource hS hq)).intervalIntegrable (0 : ℝ) σ
  have hir : IntervalIntegrable (fun t => zeroKernel σ t * extendNeckSource hS r t) MeasureTheory.volume 0 σ := ((continuous_zeroKernel_right σ).mul (continuous_extendNeckSource hS hr)).intervalIntegrable (0 : ℝ) σ
  have heq : (fun t => zeroKernel σ t * extendNeckSource hS (fun x => q x + r x) t) =
      fun t => zeroKernel σ t * extendNeckSource hS q t + zeroKernel σ t * extendNeckSource hS r t := by
    funext t
    change zeroKernel σ t * (q _ + r _) = zeroKernel σ t * q _ + zeroKernel σ t * r _
    ring
  unfold finiteZeroSolution zeroPotential
  rw [heq, intervalIntegral.integral_add hiq hir]

theorem finiteZeroSolution_const_mul {S : ℝ} (hS : 0 ≤ S) (q : Set.Icc (-S) S → ℝ) (c σ : ℝ) :
    finiteZeroSolution hS (fun t => c * q t) σ = c * finiteZeroSolution hS q σ := by
  have heq : (fun t => zeroKernel σ t * extendNeckSource hS (fun x => c * q x) t) =
      fun t => c * (zeroKernel σ t * extendNeckSource hS q t) := by
    funext t
    change zeroKernel σ t * (c * q _) = c * (zeroKernel σ t * q _)
    ring
  unfold finiteZeroSolution zeroPotential
  rw [heq, intervalIntegral.integral_const_mul]

end Steklov.Realization.Analytic.Neck
