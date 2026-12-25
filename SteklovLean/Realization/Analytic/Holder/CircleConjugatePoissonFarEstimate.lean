module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBounds
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonKernelDifference

@[expose] public section

/-! # Genuine far-region bounds for the Hölder conjugate-kernel argument -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_47eea65f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_conjugate_kernel_shift_le {r x h : ℝ} (hr : 0 < r)
    (hx : |x| ≤ Real.pi) (hx0 : x ≠ 0) (hh : |h| ≤ |x| / Real.pi) :
    |circleConjugatePoissonKernel r ((x+h : ℝ) : AddCircle (2 * Real.pi)) -
      circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))| ≤
      24 * Real.pi^2 * |h| / x^2 := by
  have hlow := unitCircle_chord_lower_bound hx
  have hd : 0 < ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖ :=
    lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr hx0)) hlow
  have hθ : (fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ) ≠ 1 :=
    sub_ne_zero.mp (norm_pos_iff.mp hd)
  have hlow' : 2 * |x| ≤ ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖ * Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp (by simpa only [div_mul_eq_mul_div] using hlow)
  have hsmall : |(x+h)-x| ≤ ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖ / 2 := by
    simp only [add_sub_cancel_left]
    apply hh.trans
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith
  have hb := abs_conjugate_kernel_sub_le_chord hr hθ hsmall
  simp only [add_sub_cancel_left] at hb
  apply hb.trans
  have hxl : |x| ≤ Real.pi * ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖ := by
    nlinarith [abs_nonneg x]
  have hsq : x^2 ≤ Real.pi^2 * ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖^2 := by
    simpa only [sq_abs, mul_pow] using
      (sq_le_sq₀ (abs_nonneg x) (mul_nonneg Real.pi_pos.le hd.le)).mpr hxl
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_ne_zero hx0)).mpr
  calc
    _ ≤ (24 * |h|) * (Real.pi^2 * ‖(fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ)-1‖^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

theorem conjugate_far_source_integrand_bound {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) {r x h : ℝ} (hr : 0 < r)
    (hx : |x| ≤ Real.pi) (hx0 : x ≠ 0) (hh : |h| ≤ |x| / Real.pi)
    (θ : AddCircle (2 * Real.pi)) :
    |(circleConjugatePoissonKernel r ((x+h : ℝ) : AddCircle (2 * Real.pi)) -
        circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))) *
      (values q (θ-(x : AddCircle (2 * Real.pi))) - values q θ)| ≤
      24 * Real.pi^2 * ‖q‖ * |h| * |x| ^ ((α : ℝ)-2) := by
  have hn : ‖(x : AddCircle (2 * Real.pi))‖ = |x| := by
    apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (show 2 * Real.pi ≠ 0 by positivity)).mpr
    simpa only [abs_of_pos (show 0 < 2 * Real.pi by positivity), mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using hx
  have hdist : dist (θ-(x : AddCircle (2 * Real.pi))) θ = |x| := by
    rw [dist_eq_norm]
    have he : (θ-(x : AddCircle (2 * Real.pi)))-θ = -(x : AddCircle (2 * Real.pi)) := by abel
    rw [he, norm_neg, hn]
  have hq := values_holder_bound q (θ-(x : AddCircle (2 * Real.pi))) θ
  rw [hdist] at hq
  calc
    _ = |circleConjugatePoissonKernel r ((x+h : ℝ) : AddCircle (2 * Real.pi)) -
        circleConjugatePoissonKernel r (x : AddCircle (2 * Real.pi))| *
        |values q (θ-(x : AddCircle (2 * Real.pi))) - values q θ| := abs_mul _ _
    _ ≤ (24 * Real.pi^2 * |h| / x^2) * (‖q‖ * |x| ^ (α : ℝ)) :=
      mul_le_mul (abs_conjugate_kernel_shift_le hr hx hx0 hh) hq (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub (abs_pos.mpr hx0), Real.rpow_two, sq_abs]
      ring

theorem integral_conjugate_far_majorant_le {α : ℝ≥0} (hα : (α : ℝ) < 1)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    (∫ x in δ..Real.pi, x ^ ((α : ℝ)-2)) ≤ δ ^ ((α : ℝ)-1) / (1-(α : ℝ)) := by
  have hzero : (0 : ℝ) ∉ uIcc δ Real.pi := by
    rw [uIcc_of_le hδπ]
    intro hz
    linarith [hz.1]
  rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), show (α : ℝ)-2+1 = (α : ℝ)-1 by ring]
  have he : (Real.pi ^ ((α : ℝ)-1) - δ ^ ((α : ℝ)-1)) / ((α : ℝ)-1) =
      (δ ^ ((α : ℝ)-1) - Real.pi ^ ((α : ℝ)-1)) / (1-(α : ℝ)) := by
    rw [show (α : ℝ)-1 = -(1-(α : ℝ)) by ring, div_neg]
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg Real.pi_pos.le _)) (by linarith)

end Steklov.Realization.Analytic.Holder
