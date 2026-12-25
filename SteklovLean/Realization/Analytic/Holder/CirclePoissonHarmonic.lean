module

public import SteklovLean.Realization.Analytic.Holder.CircleConvolutionSmoothing
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonAngularKernel
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSecondRadial

@[expose] public section

/-! # The genuine Poisson reference solves the cylinder harmonic equation -/
noncomputable section
open scoped Topology NNReal
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Set
local instance localInstance_b3d221fa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circlePoissonAngularValue (r : ℝ) (F : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ y, circlePoissonAngularKernel r y * F (θ-y) ∂AddCircle.haarAddCircle

def circlePoissonSecondAngularValue (r : ℝ) (F : C(AddCircle (2 * Real.pi), ℝ))
    (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ y, circlePoissonSecondAngularKernel r y * F (θ-y) ∂AddCircle.haarAddCircle

theorem hasDerivAt_logarithmicPoissonValue_angle_kernel
    (F : C(AddCircle (2 * Real.pi), ℝ)) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => logarithmicPoissonValue F t (x : AddCircle (2 * Real.pi)))
      (circlePoissonAngularValue (Real.exp (-t)) F (θ : AddCircle (2 * Real.pi))) θ := by
  have hr0 := (Real.exp_pos (-t)).le
  have hr1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  unfold logarithmicPoissonValue
  rw [circlePoissonFamily_eq hr0 hr1]
  exact hasDerivAt_circleKernelConvolution_kernel
    ⟨circlePoissonKernel (Real.exp (-t)), continuous_circlePoissonKernel hr0 hr1⟩
    ⟨circlePoissonAngularKernel (Real.exp (-t)), continuous_circlePoissonAngularKernel hr0 hr1⟩ F
    (hasDerivAt_circlePoissonKernel_angle hr0 hr1) θ

theorem hasDerivAt_circlePoissonAngularValue {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (F : C(AddCircle (2 * Real.pi), ℝ)) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => circlePoissonAngularValue r F (x : AddCircle (2 * Real.pi)))
      (circlePoissonSecondAngularValue r F (θ : AddCircle (2 * Real.pi))) θ :=
  hasDerivAt_circleKernelConvolution_kernel
    ⟨circlePoissonAngularKernel r, continuous_circlePoissonAngularKernel hr0 hr1⟩
    ⟨circlePoissonSecondAngularKernel r, continuous_circlePoissonSecondAngularKernel hr0 hr1⟩ F
    (hasDerivAt_circlePoissonAngularKernel hr0 hr1) θ

theorem logarithmicPoisson_second_angular_deriv (F : C(AddCircle (2 * Real.pi), ℝ))
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => logarithmicPoissonValue F t
      (y : AddCircle (2 * Real.pi))) x) θ =
      circlePoissonSecondAngularValue (Real.exp (-t)) F (θ : AddCircle (2 * Real.pi)) := by
  have he : (fun x : ℝ => deriv (fun y : ℝ => logarithmicPoissonValue F t
      (y : AddCircle (2 * Real.pi))) x) =
      (fun x : ℝ => circlePoissonAngularValue (Real.exp (-t)) F (x : AddCircle (2 * Real.pi))) := by
    funext x
    exact (hasDerivAt_logarithmicPoissonValue_angle_kernel F ht x).deriv
  rw [he]
  exact (hasDerivAt_circlePoissonAngularValue (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) F θ).deriv

theorem circlePoissonIntegral_polar_equation {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (F : C(AddCircle (2 * Real.pi), ℝ)) (θ : AddCircle (2 * Real.pi)) :
    r * circlePoissonRadialValue r F θ + r^2 * circlePoissonSecondRadialValue r F θ +
      circlePoissonSecondAngularValue r F θ = 0 := by
  have hK1 : Continuous (circlePoissonRadialKernel r) :=
    continuousOn_circlePoissonRadialKernel_joint.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hr0, hr1⟩, mem_univ y⟩)
  have hK2 : Continuous (circlePoissonSecondRadialKernel r) :=
    continuousOn_circlePoissonSecondRadialKernel_joint.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hr0, hr1⟩, mem_univ y⟩)
  have hF : Continuous (fun y : AddCircle (2 * Real.pi) => F (θ-y)) :=
    F.continuous.comp (continuous_const.sub continuous_id)
  have h1 := (hK1.mul hF).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have h2 := (hK2.mul hF).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hA := ((continuous_circlePoissonSecondAngularKernel hr0.le hr1).mul hF).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  change r * (∫ y, circlePoissonRadialKernel r y * F (θ-y) ∂AddCircle.haarAddCircle) +
    r^2 * (∫ y, circlePoissonSecondRadialKernel r y * F (θ-y) ∂AddCircle.haarAddCircle) +
    (∫ y, circlePoissonSecondAngularKernel r y * F (θ-y) ∂AddCircle.haarAddCircle) = 0
  calc
    _ = ∫ y, r * (circlePoissonRadialKernel r y * F (θ-y)) +
        r^2 * (circlePoissonSecondRadialKernel r y * F (θ-y)) +
        circlePoissonSecondAngularKernel r y * F (θ-y) ∂AddCircle.haarAddCircle := by
      have h12 := integral_add (h1.const_mul r) (h2.const_mul (r^2))
      have h123 := integral_add ((h1.const_mul r).add (h2.const_mul (r^2))) hA
      simp only [Pi.add_apply, Pi.mul_apply] at h12 h123
      rw [h12] at h123
      simp only [integral_const_mul] at h123
      exact h123.symm
    _ = ∫ _ : AddCircle (2 * Real.pi), (0 : ℝ) ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards with y
      have h := circlePoissonKernel_polar_equation hr0.le hr1 y
      linear_combination F (θ-y) * h
    _ = 0 := integral_zero _ _

/-- The actual pure coordinate second derivatives of the genuine Poisson
extension satisfy the cylinder Laplace equation for every continuous input. -/
theorem logarithmicPoisson_harmonic (F : C(AddCircle (2 * Real.pi), ℝ))
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => logarithmicPoissonValue F y
      (θ : AddCircle (2 * Real.pi))) x) t +
    deriv (fun x : ℝ => deriv (fun y : ℝ => logarithmicPoissonValue F t
      (y : AddCircle (2 * Real.pi))) x) θ = 0 := by
  rw [logarithmicPoisson_second_radial_deriv F ht, logarithmicPoisson_second_angular_deriv F ht]
  exact circlePoissonIntegral_polar_equation (Real.exp_pos (-t))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) F _

/-- For genuinely twice differentiable data the second radial derivative
is minus the actual Poisson integral of the original second derivative. -/
theorem logarithmicPoissonSecondRadial_eq_neg
    (F G H : C(AddCircle (2 * Real.pi), ℝ))
    (hFG : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => F (x : AddCircle (2 * Real.pi)))
      (G (θ : AddCircle (2 * Real.pi))) θ)
    (hGH : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => G (x : AddCircle (2 * Real.pi)))
      (H (θ : AddCircle (2 * Real.pi))) θ)
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    logarithmicPoissonSecondRadial F t (θ : AddCircle (2 * Real.pi)) =
      -logarithmicPoissonValue H t (θ : AddCircle (2 * Real.pi)) := by
  have h := logarithmicPoisson_harmonic F ht θ
  rw [logarithmicPoisson_second_radial_deriv F ht] at h
  have he : (fun x : ℝ => deriv (fun y : ℝ => logarithmicPoissonValue F t
      (y : AddCircle (2 * Real.pi))) x) =
      (fun x : ℝ => logarithmicPoissonValue G t (x : AddCircle (2 * Real.pi))) := by
    funext x
    exact (hasDerivAt_logarithmicPoissonValue_angle F G hFG t x).deriv
  rw [he, (hasDerivAt_logarithmicPoissonValue_angle G H hGH t θ).deriv] at h
  linarith

end Steklov.Realization.Analytic.Holder
