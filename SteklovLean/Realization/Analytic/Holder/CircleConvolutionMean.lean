module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBoundary

@[expose] public section

/-! Exact mean of actual circle convolution, including the conjugate kernel's zero mean. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_03a3bda6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem integral_circleKernelConvolutionMap (K F : C(AddCircle (2*Real.pi),ℝ)) :
    (∫ x, circleKernelConvolutionMap K F x ∂AddCircle.haarAddCircle) =
      (∫ y, K y ∂AddCircle.haarAddCircle)*(∫ x, F x ∂AddCircle.haarAddCircle) := by
  have hc : Continuous (fun p : AddCircle (2*Real.pi) × AddCircle (2*Real.pi) => K p.2*F (p.1-p.2)) := by fun_prop
  have hi := hc.integrable_of_hasCompactSupport
    (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2*Real.pi))).prod AddCircle.haarAddCircle)
    (HasCompactSupport.of_compactSpace _)
  change (∫ x, ∫ y, K y*F (x-y) ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle) = _
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul,integral_sub_right_eq_self]
  exact integral_mul_const _ _

theorem integral_circleConjugatePoissonContinuous {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) :
    (∫ θ, circleConjugatePoissonContinuous hr0 hr1 F θ ∂AddCircle.haarAddCircle) = 0 := by
  rw [circleConjugatePoissonContinuous,integral_circleKernelConvolutionMap]
  change (∫ y, circleConjugatePoissonKernel r y ∂AddCircle.haarAddCircle)*_ = 0
  rw [integral_circleConjugatePoissonKernel r,zero_mul]

end Steklov.Realization.Analytic.Holder
