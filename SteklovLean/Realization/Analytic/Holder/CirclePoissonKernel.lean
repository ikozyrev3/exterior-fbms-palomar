module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.MetricSpace.HolderNorm
import all Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-! # The genuine disk Poisson kernel on the normalized angular circle
The kernel is positive, continuous, and has mass one for normalized Haar.
No boundary regularity estimate is assumed.
-/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Complex InnerProductSpace
local instance localInstance_71d4db9e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem unit_fourier_eq_circleMap (t : ℝ) :
    (fourier 1 (t : AddCircle (2 * Real.pi)) : ℂ) = circleMap 0 1 t := by
  rw [fourier_coe_apply]
  simp only [circleMap, Complex.ofReal_one, zero_add, one_mul, Int.cast_one, mul_one]
  congr 1
  push_cast
  field_simp

theorem normalized_circleIntegral_eq_circleAverage (F : ℂ → ℝ) :
    (∫ θ : AddCircle (2 * Real.pi), F (fourier 1 θ) ∂AddCircle.haarAddCircle) =
      Real.circleAverage F 0 1 := by
  rw [AddCircle.integral_haarAddCircle, Real.circleAverage,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
  rw [zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [unit_fourier_eq_circleMap]

def circlePoissonKernel (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  poissonKernel 0 (r : ℂ) (fourier 1 θ)

theorem circlePoissonKernel_denominator_ne {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2 * Real.pi)) : (fourier 1 θ : ℂ) - (r : ℂ) ≠ 0 := by
  intro h
  have hn := congrArg norm (sub_eq_zero.mp h)
  simp only [fourier_apply, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at hn
  linarith

theorem continuous_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (circlePoissonKernel r) := by
  have hc : Continuous (fun θ : AddCircle (2 * Real.pi) => (fourier 1 θ : ℂ)) := (map_continuous (fourier 1))
  unfold circlePoissonKernel poissonKernel
  exact ((hc.sub continuous_const).norm.pow 2 |>.sub (continuous_const.norm.pow 2)).div
    (((hc.sub continuous_const).sub (continuous_const.sub continuous_const)).norm.pow 2)
    (fun θ => pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa only [sub_zero] using circlePoissonKernel_denominator_ne hr0 hr1 θ)))

theorem circlePoissonKernel_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2 * Real.pi)) : 0 ≤ circlePoissonKernel r θ := by
  unfold circlePoissonKernel poissonKernel
  simp only [sub_zero, fourier_apply, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, one_pow]
  apply div_nonneg _ (sq_nonneg _)
  nlinarith

theorem integral_circlePoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ θ : AddCircle (2 * Real.pi), circlePoissonKernel r θ ∂AddCircle.haarAddCircle) = 1 := by
  have hw : (r : ℂ) ∈ Metric.ball 0 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have h := (harmonicOnNhd_const (1 : ℝ) : HarmonicOnNhd (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall 0 1)).circleAverage_poissonKernel_smul hw
  have he : Real.circleAverage (poissonKernel 0 (r : ℂ)) 0 1 = 1 := by
    change Real.circleAverage (fun z => poissonKernel 0 (r : ℂ) z * (1 : ℝ)) 0 1 = 1 at h
    simpa only [mul_one] using h
  exact (normalized_circleIntegral_eq_circleAverage (poissonKernel 0 (r : ℂ))).trans he

end Steklov.Realization.Analytic.Holder
