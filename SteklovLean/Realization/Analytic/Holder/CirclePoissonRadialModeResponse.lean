module

public import SteklovLean.Realization.Analytic.Holder.CircleEvenConvolutionPairing
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonModeResponse
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonRadial

@[expose] public section

/-! Actual differentiated Poisson response of the original harmonic modes. -/
noncomputable section
open scoped ComplexConjugate
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set
local instance localInstance_97fed557_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circlePoissonRadialKernel_even (r : ℝ) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonRadialKernel r (-θ) = circlePoissonRadialKernel r θ := by
  have hf : (fourier 1 (-θ) : ℂ) = conj (fourier 1 θ) := by
    change (AddCircle.toCircle (1 • (-θ)) : ℂ) = _
    rw [smul_neg]
    exact fourier_neg'
  unfold circlePoissonRadialKernel circlePoissonDenominator circleCosine
  rw [hf]
  simp only [Complex.conj_re]

theorem circlePoissonRadialValue_mode {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (n : ℕ) (sine : Bool) (θ : AddCircle (2 * Real.pi)) :
    circlePoissonRadialValue r (circleC2ModeValue n sine) θ =
      (n : ℝ) * r^(n-1) * realAngularMode (2 * Real.pi) sine (n : ℤ) θ := by
  have hd := hasDerivAt_circlePoissonFamily_radius hr0 hr1 (circleC2ModeValue n sine) θ
  have he : (fun x => circlePoissonFamily x (circleC2ModeValue n sine) θ) =ᶠ[nhds r]
      (fun x => x^n * realAngularMode (2 * Real.pi) sine (n : ℤ) θ) := by
    filter_upwards [Ioo_mem_nhds hr0 hr1] with x hx
    have h := congrArg (fun F : C(AddCircle (2 * Real.pi),ℝ) => F θ)
      (circlePoissonFamily_mode hx.1.le hx.2.le n sine)
    exact h
  have hp := ((hasDerivAt_id r).pow n).mul_const (realAngularMode (2 * Real.pi) sine (n : ℤ) θ)
  have hu := (hd.congr_of_eventuallyEq he.symm).unique hp
  simpa only [mul_one,id_eq] using! hu

theorem angularMoment_circlePoissonRadialValue {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2 * Real.pi),ℝ)) (n : ℕ) (sine : Bool) :
    angularMoment (2 * Real.pi) (fun θ => circlePoissonRadialValue r F θ) sine (n : ℤ) =
      ((n : ℝ) * r^(n-1)) * angularMoment (2 * Real.pi) F sine (n : ℤ) := by
  let K : C(AddCircle (2 * Real.pi),ℝ) := ⟨circlePoissonRadialKernel r,
    continuousOn_circlePoissonRadialKernel_joint.comp_continuous
      (continuous_const.prodMk continuous_id) (fun θ => ⟨⟨hr0,hr1⟩,mem_univ θ⟩)⟩
  let M := circleC2ModeValue n sine
  have h := circleEvenConvolution_pairing K F M (circlePoissonRadialKernel_even r)
  change (∫ θ, M θ * circleKernelConvolutionMap K F θ ∂AddCircle.haarAddCircle) =
    ((n : ℝ) * r^(n-1)) * (∫ θ, M θ * F θ ∂AddCircle.haarAddCircle)
  rw [h]
  have hm (θ : AddCircle (2 * Real.pi)) : circleKernelConvolutionMap K M θ =
      ((n : ℝ) * r^(n-1)) * M θ := circlePoissonRadialValue_mode hr0 hr1 n sine θ
  simp_rw [hm,mul_assoc]
  simpa only [mul_assoc] using! integral_const_mul (μ := AddCircle.haarAddCircle)
    ((n : ℝ) * r^(n-1)) (fun θ : AddCircle (2 * Real.pi) => M θ * F θ)

end Steklov.Realization.Analytic.Holder
