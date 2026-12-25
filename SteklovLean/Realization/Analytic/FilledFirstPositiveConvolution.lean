module

public import SteklovLean.Realization.Analytic.FilledFirstPositiveGreenBound
public import SteklovLean.Realization.Analytic.FilledHigherConvolution

@[expose] public section

/-! Weighted value bound for every positive c, with the explicit 1/c
loss of the actual first-mode Green kernel. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set MeasureTheory Neck

theorem filledFirstGreen_positive_source_majorant {c δ A a t s : ℝ}
    (hc : 0<c) (ha : 0≤a) (hw : zeroField a=c) (hδ : 0≤δ) (hA : 0≤A)
    (ht : a≤t) (hs : a≤s) {q : ℝ → ℝ} (hq : |q s|≤A*Real.exp (-δ*s)) :
    |filledFirstGreen c a t s*q s|≤
      ((2/c+3)*A*Real.exp (-δ*t))*Real.exp (-(1-δ)*|t-s|) := by
  rw [abs_mul]
  have hp := mul_le_mul (abs_filledFirstGreen_positive_bound hc ha hw ht hs) hq (abs_nonneg _)
    (by positivity : 0≤(2/c+3)*Real.exp (-|t-s|))
  have he := weighted_exponential_kernel_bound (k := 1) (t := t) (s := s) hδ
  simp only [neg_mul,one_mul] at he
  have hm := mul_le_mul_of_nonneg_left he (show 0≤(2/c+3)*A by positivity)
  simp only [neg_mul] at hp hm ⊢
  calc
    _ ≤ ((2/c+3)*Real.exp (-|t-s|))*(A*Real.exp (-δ*s)) := by simpa only [neg_mul] using! hp
    _ = ((2/c+3)*A)*(Real.exp (-|t-s|)*Real.exp (-δ*s)) := by ring
    _ ≤ ((2/c+3)*A)*(Real.exp (-δ*t)*Real.exp (-(1-δ)*|t-s|)) := by simpa only [neg_mul] using! hm
    _ = _ := by simp only [neg_mul]; ring

theorem filledFirstPotential_positive_weighted_bound {c δ A a t : ℝ}
    (hc : 0<c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    Real.exp (δ*t)*|filledFirstPotential c a q t|≤(2*(2/c+3))*A/(1-δ) := by
  have hb : 0<1-δ := sub_pos.mpr hδ1
  let C := (2/c+3)*A*Real.exp (-δ*t)
  have hC : 0≤C := by dsimp [C]; positivity
  have hi : IntegrableOn (fun s : ℝ => C*Real.exp (-(1-δ)*|t-s|)) (Ioi a) :=
    (integrable_laplaceKernel hb t).integrableOn.const_mul C
  have hm : ∀ᵐ s ∂(volume.restrict (Ioi a)),
      ‖filledFirstGreen c a t s*q s‖≤C*Real.exp (-(1-δ)*|t-s|) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    exact filledFirstGreen_positive_source_majorant hc ha hw hδ hA ht hs.le (hdecay s hs.le)
  have hn := norm_integral_le_of_norm_le hi hm
  rw [Real.norm_eq_abs,integral_const_mul] at hn
  have hp := mul_le_mul_of_nonneg_left (integral_laplaceKernel_halfLine_le hb a t) hC
  have hu : |filledFirstPotential c a q t|≤C*(2/(1-δ)) := hn.trans hp
  have he : Real.exp (δ*t)*Real.exp (-δ*t)=1 := by
    rw [← Real.exp_add,show δ*t+(-δ*t)=0 by ring,Real.exp_zero]
  calc
    _ ≤ Real.exp (δ*t)*(C*(2/(1-δ))) := mul_le_mul_of_nonneg_left hu (Real.exp_pos (δ*t)).le
    _ = (Real.exp (δ*t)*Real.exp (-δ*t))*((2*(2/c+3))*A/(1-δ)) := by dsimp [C]; ring
    _ = _ := by rw [he,one_mul]

end Steklov.Realization.Analytic
