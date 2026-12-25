module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonKernel
public import SteklovLean.Realization.Analytic.Holder.CircleConvolutionDerivativeTransfer
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadial

@[expose] public section

/-! # Actual mixed derivatives as conjugate Poisson integrals of second data -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set
local instance localInstance_31970719_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleConjugatePoissonValue (r : ℝ) (F : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ y, circleConjugatePoissonKernel r y * F (θ-y) ∂AddCircle.haarAddCircle

theorem circleConjugatePoissonValue_centered {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (F : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    circleConjugatePoissonValue r F θ =
      ∫ y, circleConjugatePoissonKernel r y * (F (θ-y) - F θ) ∂AddCircle.haarAddCircle := by
  have hk := continuous_circleConjugatePoissonKernel hr0 hr1
  have hK := hk.integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hKF : Integrable (fun y : AddCircle (2 * Real.pi) => circleConjugatePoissonKernel r y * F (θ-y)) AddCircle.haarAddCircle :=
    (hk.mul (F.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold circleConjugatePoissonValue
  simp_rw [mul_sub]
  rw [integral_sub hKF (hK.mul_const (F θ)), integral_mul_const,
    integral_circleConjugatePoissonKernel, zero_mul, sub_zero]

/-- Transfer is proved using the two actual derivatives of convolution,
not an assumed weak integration-by-parts identity. -/
theorem circleConjugatePoissonValue_derivative_transfer {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (G H : C(AddCircle (2 * Real.pi), ℝ))
    (hGH : ∀ t : ℝ, HasDerivAt (fun x : ℝ => G (x : AddCircle (2 * Real.pi)))
      (H (t : AddCircle (2 * Real.pi))) t) (θ : AddCircle (2 * Real.pi)) :
    r * circlePoissonRadialValue r G θ = circleConjugatePoissonValue r H θ := by
  have hD : Continuous (circlePoissonRadialKernel r) :=
    continuousOn_circlePoissonRadialKernel_joint.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hr0, hr1⟩, mem_univ y⟩)
  let K : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨circleConjugatePoissonKernel r, continuous_circleConjugatePoissonKernel hr0.le hr1⟩
  let L : C(AddCircle (2 * Real.pi), ℝ) := ⟨fun y => r * circlePoissonRadialKernel r y, continuous_const.mul hD⟩
  have he := circleKernelConvolution_derivative_transfer K L G H
    (hasDerivAt_circleConjugatePoissonKernel_angle hr0.le hr1) hGH
  have hv := congrArg (fun V : C(AddCircle (2 * Real.pi), ℝ) => V θ) he
  change (∫ y, (r * circlePoissonRadialKernel r y) * G (θ-y) ∂AddCircle.haarAddCircle) =
    circleConjugatePoissonValue r H θ at hv
  simp_rw [mul_assoc] at hv
  rw [integral_const_mul] at hv
  exact hv

theorem logarithmicPoissonRadial_eq_conjugate
    (G H : C(AddCircle (2 * Real.pi), ℝ))
    (hGH : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => G (x : AddCircle (2 * Real.pi)))
      (H (θ : AddCircle (2 * Real.pi))) θ)
    {t : ℝ} (ht : 0 < t) (θ : AddCircle (2 * Real.pi)) :
    logarithmicPoissonRadial G t θ = -circleConjugatePoissonValue (Real.exp (-t)) H θ := by
  unfold logarithmicPoissonRadial
  rw [neg_mul, circleConjugatePoissonValue_derivative_transfer (Real.exp_pos (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) G H hGH θ]


end Steklov.Realization.Analytic.Holder
