module

public import SteklovLean.Realization.Analytic.Holder.CircleConvolutionSmoothing

@[expose] public section

/-! True Haar self-adjoint pairing for convolution by an even continuous kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_65f183cf_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circleEvenConvolution_pairing (K F G : C(AddCircle (2 * Real.pi),ℝ))
    (hK : ∀ θ, K (-θ) = K θ) :
    (∫ θ, G θ * circleKernelConvolutionMap K F θ ∂AddCircle.haarAddCircle) =
      ∫ θ, circleKernelConvolutionMap K G θ * F θ ∂AddCircle.haarAddCircle := by
  have hc : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) =>
      G p.1 * (F p.2 * K (p.1-p.2))) := by fun_prop
  have hi := hc.integrable_of_hasCompactSupport
    (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))).prod AddCircle.haarAddCircle)
    (HasCompactSupport.of_compactSpace _)
  rw [circleKernelConvolutionMap_comm K F,circleKernelConvolutionMap_comm K G]
  change (∫ x, G x * (∫ y, F y * K (x-y) ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle) =
    ∫ y, (∫ x, G x * K (y-x) ∂AddCircle.haarAddCircle) * F y ∂AddCircle.haarAddCircle
  simp_rw [← integral_const_mul,← integral_mul_const]
  calc
    _ = ∫ y, ∫ x, G x * (F y * K (x-y)) ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with x
      have he : x-y = -(y-x) := by abel
      rw [he,hK]
      ring

end Steklov.Realization.Analytic.Holder
