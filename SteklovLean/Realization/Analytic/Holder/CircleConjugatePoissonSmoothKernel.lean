module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.TransferInstance
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonKernel

@[expose] public section

/-! # Radius-uniform smoothness estimates for the genuine conjugate kernel -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_0d4dc1c4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem conjugate_angular_derivative_rational (r : ℝ) (θ : AddCircle (2 * Real.pi)) :
    r * circlePoissonRadialKernel r θ =
      ((2*r * circleCosine (2 * Real.pi) 1 θ) * circlePoissonDenominator r θ -
        4*r^2 * (circleSine (2 * Real.pi) 1 θ)^2) / (circlePoissonDenominator r θ)^2 := by
  rw [circlePoissonRadialKernel_simplified]
  rw [← mul_div_assoc]
  congr 1
  unfold circlePoissonDenominator
  linear_combination 4*r^2 * circleCosine_sq_add_circleSine_sq θ

theorem hasDerivAt_conjugate_kernel_angle_of_chord {r : ℝ} (hr : 0 < r) (t : ℝ)
    (ht : (fourier 1 (t : AddCircle (2 * Real.pi)) : ℂ) ≠ 1) :
    HasDerivAt (fun x : ℝ => circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi)))
      (r * circlePoissonRadialKernel r (t : AddCircle (2 * Real.pi))) t := by
  have hs : HasDerivAt (fun x : ℝ => circleSine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)))
      (circleCosine (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi))) t := by
    simpa only [Int.cast_one, one_mul] using Neck.hasDerivAt_unitCircleSine 1 t
  have h := (hs.const_mul (2*r)).div (hasDerivAt_circlePoissonDenominator_angle r t)
    (ne_of_gt (circlePoissonDenominator_pos_of_chord hr _ ht))
  convert! h using 1
  rw [conjugate_angular_derivative_rational]
  ring

/-- The derivative bound is uniform in every positive radius, including
the singular boundary radius away from the identity character. -/
theorem abs_conjugate_angular_derivative_le_chord {r : ℝ} (hr : 0 < r)
    (θ : AddCircle (2 * Real.pi)) (hθ : (fourier 1 θ : ℂ) ≠ 1) :
    |r * circlePoissonRadialKernel r θ| ≤ 6 / ‖(fourier 1 θ : ℂ)-1‖^2 := by
  have hD := circlePoissonDenominator_pos_of_chord hr θ hθ
  have hd : 0 < ‖(fourier 1 θ : ℂ)-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hθ)
  have hc : |circleCosine (2 * Real.pi) 1 θ| ≤ 1 := by
    simpa only [circleCosine, fourier_apply, Circle.norm_coe] using Complex.abs_re_le_norm (fourier 1 θ)
  have hs : |circleSine (2 * Real.pi) 1 θ| ≤ ‖(fourier 1 θ : ℂ)-1‖ := by
    simpa only [circleSine, Complex.sub_im, Complex.one_im, sub_zero] using Complex.abs_im_le_norm ((fourier 1 θ : ℂ)-1)
  have hsq : (circleSine (2 * Real.pi) 1 θ)^2 ≤ ‖(fourier 1 θ : ℂ)-1‖^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hd.le).mpr hs
  have hb : r * ‖(fourier 1 θ : ℂ)-1‖^2 ≤ circlePoissonDenominator r θ := by
    rw [circlePoissonDenominator_chord]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hsD : r * (circleSine (2 * Real.pi) 1 θ)^2 ≤ circlePoissonDenominator r θ :=
    (mul_le_mul_of_nonneg_left hsq hr.le).trans hb
  have hA : |(2*r * circleCosine (2 * Real.pi) 1 θ) * circlePoissonDenominator r θ| ≤
      2*r * circlePoissonDenominator r θ := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 2*r by positivity), abs_of_pos hD]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hD.le).trans_eq (by ring)
  have hB : |4*r^2 * (circleSine (2 * Real.pi) 1 θ)^2| ≤ 4*r * circlePoissonDenominator r θ := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsD (show 0 ≤ 4*r by positivity)]
  have hN : |(2*r * circleCosine (2 * Real.pi) 1 θ) * circlePoissonDenominator r θ -
      4*r^2 * (circleSine (2 * Real.pi) 1 θ)^2| ≤ 6*r * circlePoissonDenominator r θ := by
    exact (abs_sub _ _).trans ((add_le_add hA hB).trans_eq (by ring))
  rw [conjugate_angular_derivative_rational, abs_div, abs_of_pos (sq_pos_of_pos hD)]
  apply (div_le_div_iff₀ (sq_pos_of_pos hD) (sq_pos_of_pos hd)).mpr
  calc
    _ ≤ (6*r * circlePoissonDenominator r θ) * ‖(fourier 1 θ : ℂ)-1‖^2 :=
      mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ = (6 * circlePoissonDenominator r θ) * (r * ‖(fourier 1 θ : ℂ)-1‖^2) := by ring
    _ ≤ (6 * circlePoissonDenominator r θ) * circlePoissonDenominator r θ :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end Steklov.Realization.Analytic.Holder
