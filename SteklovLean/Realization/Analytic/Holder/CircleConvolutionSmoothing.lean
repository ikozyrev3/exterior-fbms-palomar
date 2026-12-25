module

public import SteklovLean.Realization.Analytic.Holder.CirclePositiveAverageJet

@[expose] public section

/-! # Genuine circle convolution commutes and smooth kernels differentiate -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_4fe7109c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circleKernelConvolutionMap_comm (K F : C(AddCircle (2 * Real.pi), ℝ)) :
    circleKernelConvolutionMap K F = circleKernelConvolutionMap F K := by
  ext θ
  change (∫ y, K y * F (θ-y) ∂AddCircle.haarAddCircle) =
    ∫ y, F y * K (θ-y) ∂AddCircle.haarAddCircle
  calc
    _ = ∫ y, K (θ-y) * F (θ-(θ-y)) ∂AddCircle.haarAddCircle :=
      (integral_sub_left_eq_self (fun y => K y * F (θ-y)) AddCircle.haarAddCircle θ).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      have he : θ-(θ-y) = y := by abel
      rw [he, mul_comm]

/-- Angular differentiation can act on a genuinely differentiable kernel
without any differentiability assumption on the continuous input. -/
theorem hasDerivAt_circleKernelConvolution_kernel
    (K L F : C(AddCircle (2 * Real.pi), ℝ))
    (hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => K (x : AddCircle (2 * Real.pi)))
      (L (t : AddCircle (2 * Real.pi))) t) (t : ℝ) :
    HasDerivAt (fun x : ℝ => circleKernelConvolutionMap K F (x : AddCircle (2 * Real.pi)))
      (circleKernelConvolutionMap L F (t : AddCircle (2 * Real.pi))) t := by
  have h := hasDerivAt_circleKernelConvolutionMap F K L hd t
  rw [circleKernelConvolutionMap_comm F K, circleKernelConvolutionMap_comm F L] at h
  exact h

end Steklov.Realization.Analytic.Holder
