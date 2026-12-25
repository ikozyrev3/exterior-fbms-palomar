module

public import SteklovLean.Realization.Analytic.Holder.CircleC2ModeJet
public import SteklovLean.Realization.Analytic.Holder.CircleEvenConvolutionPairing
public import SteklovLean.Realization.Analytic.Holder.CircleFirstMomentDerivative
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonHarmonic
public import SteklovLean.Realization.Analytic.Holder.CircleSmoothSynthesis

@[expose] public section

/-! Genuine moment response of the actual angular Poisson derivative for arbitrary continuous inputs. -/
noncomputable section
open scoped ComplexConjugate
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory
local instance localInstance_e8de0777_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem circlePoissonKernel_even (r : ℝ) (θ : AddCircle (2*Real.pi)) :
    circlePoissonKernel r (-θ) = circlePoissonKernel r θ := by
  have hf : (fourier 1 (-θ) : ℂ) = conj (fourier 1 θ) := by
    change (AddCircle.toCircle (1 • (-θ)) : ℂ) = _
    rw [smul_neg]
    exact fourier_neg'
  simp only [circlePoissonKernel_rational,circlePoissonDenominator,circleCosine,hf,Complex.conj_re]

theorem angularMoment_circlePoissonFamily {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) (n : ℕ) (sine : Bool) :
    angularMoment (2*Real.pi) (circlePoissonFamily r F) sine (n : ℤ) =
      r^n*angularMoment (2*Real.pi) F sine (n : ℤ) := by
  let K : C(AddCircle (2*Real.pi),ℝ) := ⟨circlePoissonKernel r,continuous_circlePoissonKernel hr0 hr1⟩
  let M := circleC2ModeValue n sine
  rw [circlePoissonFamily_eq hr0 hr1]
  have h := circleEvenConvolution_pairing K F M (circlePoissonKernel_even r)
  change (∫ θ, M θ*circleKernelConvolutionMap K F θ ∂AddCircle.haarAddCircle) =
    r^n*(∫ θ, M θ*F θ ∂AddCircle.haarAddCircle)
  rw [h]
  have hm (θ : AddCircle (2*Real.pi)) : circleKernelConvolutionMap K M θ = r^n*M θ :=
    congrArg (fun f : C(AddCircle (2*Real.pi),ℝ) => f θ) (circlePoissonContinuousCLM_mode hr0 hr1 sine n)
  simp_rw [hm,mul_assoc]
  exact integral_const_mul _ _

theorem angularMoment_circlePoissonAngularValue {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (F : C(AddCircle (2*Real.pi),ℝ)) (n : ℕ) (sine : Bool) :
    angularMoment (2*Real.pi) (fun θ => circlePoissonAngularValue r F θ) sine (n : ℤ) =
      (if sine then -(n : ℝ) else (n : ℝ))*r^n*angularMoment (2*Real.pi) F (!sine) (n : ℤ) := by
  let K : C(AddCircle (2*Real.pi),ℝ) := ⟨circlePoissonKernel r,continuous_circlePoissonKernel hr0 hr1⟩
  let L : C(AddCircle (2*Real.pi),ℝ) := ⟨circlePoissonAngularKernel r,continuous_circlePoissonAngularKernel hr0 hr1⟩
  let G := circleKernelConvolutionMap L F
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => circlePoissonFamily r F (y : AddCircle (2*Real.pi)))
      (G (x : AddCircle (2*Real.pi))) x := by
    rw [circlePoissonFamily_eq hr0 hr1]
    exact hasDerivAt_circleKernelConvolution_kernel K L F (hasDerivAt_circlePoissonKernel_angle hr0 hr1) x
  have h := angularMoment_coordinate_derivative (circlePoissonFamily r F) G hd sine (n : ℤ)
  rw [angularMoment_circlePoissonFamily hr0 hr1] at h
  change angularMoment (2*Real.pi) (fun θ => circlePoissonAngularValue r F θ) sine (n : ℤ) = _ at h
  simpa only [Int.cast_natCast,mul_assoc] using h

end Steklov.Realization.Analytic.Holder
