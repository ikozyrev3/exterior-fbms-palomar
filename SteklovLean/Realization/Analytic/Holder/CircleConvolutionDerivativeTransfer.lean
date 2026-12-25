module

public import SteklovLean.Realization.Analytic.Holder.CircleConvolutionSmoothing

@[expose] public section

/-! # Derivative transfer between genuine circle convolution factors -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_7ba37917_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circleKernelConvolution_derivative_transfer
    (K L F G : C(AddCircle (2 * Real.pi), ℝ))
    (hKL : ∀ t : ℝ, HasDerivAt (fun x : ℝ => K (x : AddCircle (2 * Real.pi)))
      (L (t : AddCircle (2 * Real.pi))) t)
    (hFG : ∀ t : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (t : AddCircle (2 * Real.pi))) t) :
    circleKernelConvolutionMap L F = circleKernelConvolutionMap K G := by
  ext θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (hasDerivAt_circleKernelConvolution_kernel K L F hKL t).unique
    (hasDerivAt_circleKernelConvolutionMap K F G hFG t)

end Steklov.Realization.Analytic.Holder
