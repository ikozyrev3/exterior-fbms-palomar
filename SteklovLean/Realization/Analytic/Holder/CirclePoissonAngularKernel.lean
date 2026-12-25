module

public import SteklovLean.Realization.Analytic.Holder.CircleDerivatives
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonSecondKernel

@[expose] public section

/-! # Actual angular derivatives and the polar harmonic equation of the kernel -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_f77379fc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circlePoissonAngularKernel (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  (-(1-r^2) * (2*r) * circleSine (2 * Real.pi) 1 θ) / (circlePoissonDenominator r θ)^2

def circlePoissonSecondAngularKernel (r : ℝ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ((-(1-r^2) * (2*r) * circleCosine (2 * Real.pi) 1 θ) * (circlePoissonDenominator r θ)^2 -
    (-(1-r^2) * (2*r) * circleSine (2 * Real.pi) 1 θ) *
      (2 * circlePoissonDenominator r θ * (2*r * circleSine (2 * Real.pi) 1 θ))) /
      ((circlePoissonDenominator r θ)^2)^2

theorem hasDerivAt_cosine_one (t : ℝ) :
    HasDerivAt (fun x : ℝ => circleCosine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)))
      (-circleSine (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi))) t := by
  simpa only [Int.cast_one, neg_one_mul] using Neck.hasDerivAt_unitCircleCosine 1 t

theorem hasDerivAt_sine_one (t : ℝ) :
    HasDerivAt (fun x : ℝ => circleSine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)))
      (circleCosine (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi))) t := by
  simpa only [Int.cast_one, one_mul] using Neck.hasDerivAt_unitCircleSine 1 t

theorem hasDerivAt_circlePoissonDenominator_angle (r t : ℝ) :
    HasDerivAt (fun x : ℝ => circlePoissonDenominator r (x : AddCircle (2 * Real.pi)))
      (2*r * circleSine (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi))) t := by
  unfold circlePoissonDenominator
  convert! ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_cosine_one t).const_mul (2*r))).add_const (r^2) using 1
  ring

theorem hasDerivAt_circlePoissonKernel_angle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (fun x : ℝ => circlePoissonKernel r (x : AddCircle (2 * Real.pi)))
      (circlePoissonAngularKernel r (t : AddCircle (2 * Real.pi))) t := by
  simp_rw [circlePoissonKernel_rational]
  convert! (hasDerivAt_const t (1-r^2)).div (hasDerivAt_circlePoissonDenominator_angle r t)
    (ne_of_gt (circlePoissonDenominator_pos hr0 hr1 (t : AddCircle (2 * Real.pi)))) using 1
  simp only [circlePoissonAngularKernel, zero_mul, zero_sub]
  ring

theorem hasDerivAt_circlePoissonAngularKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (fun x : ℝ => circlePoissonAngularKernel r (x : AddCircle (2 * Real.pi)))
      (circlePoissonSecondAngularKernel r (t : AddCircle (2 * Real.pi))) t := by
  have hn := (hasDerivAt_sine_one t).const_mul (-(1-r^2) * (2*r))
  have hd := (hasDerivAt_circlePoissonDenominator_angle r t).pow 2
  convert! hn.div hd (pow_ne_zero 2 (ne_of_gt (circlePoissonDenominator_pos hr0 hr1
    (t : AddCircle (2 * Real.pi))))) using 1
  norm_num [circlePoissonSecondAngularKernel, Pi.pow_apply]

theorem circleCosine_sq_add_circleSine_sq (θ : AddCircle (2 * Real.pi)) :
    (circleCosine (2 * Real.pi) 1 θ)^2 + (circleSine (2 * Real.pi) 1 θ)^2 = 1 := by
  have hu : ‖(fourier 1 θ : ℂ)‖ = 1 := by simp only [fourier_apply, Circle.norm_coe]
  have h := Complex.sq_norm (fourier 1 θ)
  rw [hu, one_pow] at h
  unfold circleCosine circleSine
  simpa only [Complex.normSq_apply, sq] using h.symm

theorem circlePoissonKernel_polar_equation {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2 * Real.pi)) :
    r * circlePoissonRadialKernel r θ + r^2 * circlePoissonSecondRadialKernel r θ +
      circlePoissonSecondAngularKernel r θ = 0 := by
  have hD := ne_of_gt (circlePoissonDenominator_pos hr0 hr1 θ)
  rw [circlePoissonRadialKernel_simplified]
  unfold circlePoissonSecondRadialKernel circlePoissonSecondAngularKernel
  have he :
      r * ((2 * circleCosine (2 * Real.pi) 1 θ * (1 + r^2) - 4*r) / (circlePoissonDenominator r θ)^2) +
      r^2 * (((4*r*circleCosine (2 * Real.pi) 1 θ-4)*(circlePoissonDenominator r θ)^2 -
        (2*circleCosine (2 * Real.pi) 1 θ*(1+r^2)-4*r)*(2*circlePoissonDenominator r θ*(-2*circleCosine (2 * Real.pi) 1 θ+2*r))) /
        ((circlePoissonDenominator r θ)^2)^2) +
      ((-(1-r^2)*(2*r)*circleCosine (2 * Real.pi) 1 θ)*(circlePoissonDenominator r θ)^2 -
        (-(1-r^2)*(2*r)*circleSine (2 * Real.pi) 1 θ)*(2*circlePoissonDenominator r θ*(2*r*circleSine (2 * Real.pi) 1 θ))) /
        ((circlePoissonDenominator r θ)^2)^2 =
      (8*r^2*(1-r^2)*circlePoissonDenominator r θ *
        ((circleCosine (2 * Real.pi) 1 θ)^2 + (circleSine (2 * Real.pi) 1 θ)^2 - 1)) /
        ((circlePoissonDenominator r θ)^2)^2 := by
    field_simp
    unfold circlePoissonDenominator
    ring
  rw [he, circleCosine_sq_add_circleSine_sq]
  simp

theorem continuous_circlePoissonAngularKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (circlePoissonAngularKernel r) := by
  have hD : Continuous (fun θ : AddCircle (2 * Real.pi) => circlePoissonDenominator r θ) :=
    continuous_circlePoissonDenominator.comp (continuous_const.prodMk continuous_id)
  unfold circlePoissonAngularKernel
  exact (continuous_const.mul (continuous_circleSine (2 * Real.pi) 1)).div (hD.pow 2)
    (fun θ => pow_ne_zero _ (ne_of_gt (circlePoissonDenominator_pos hr0 hr1 θ)))

theorem continuous_circlePoissonSecondAngularKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (circlePoissonSecondAngularKernel r) := by
  have hD : Continuous (fun θ : AddCircle (2 * Real.pi) => circlePoissonDenominator r θ) :=
    continuous_circlePoissonDenominator.comp (continuous_const.prodMk continuous_id)
  have hC := continuous_circleCosine (2 * Real.pi) 1
  have hS := continuous_circleSine (2 * Real.pi) 1
  unfold circlePoissonSecondAngularKernel
  exact (((continuous_const.mul hC).mul (hD.pow 2)).sub
    ((continuous_const.mul hS).mul ((continuous_const.mul hD).mul
      (continuous_const.mul hS)))).div ((hD.pow 2).pow 2)
      (fun θ => pow_ne_zero _ (pow_ne_zero _ (ne_of_gt (circlePoissonDenominator_pos hr0 hr1 θ))))

end Steklov.Realization.Analytic.Holder
