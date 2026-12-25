module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! A finite-difference estimate for a genuine first derivative, and an
explicit rule for transferring a pointwise exponential bound to later points. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

theorem unitInterval_first_derivative_bound {f g h : ℝ → ℝ} {t C E M : ℝ}
    (hM : 0≤M) (hf : ∀ x ∈ Icc t (t+1), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc t (t+1), HasDerivAt g (h x) x)
    (ha : |f t-C|≤E) (hb : |f (t+1)-C|≤E)
    (hh : ∀ x ∈ Icc t (t+1), |h x|≤M) : |g t|≤2*E+M := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g (by linarith : t<t+1)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x ⟨hx.1.le,hx.2.le⟩)
  have he' : g s=f (t+1)-f t := by simpa using he
  have hs' : s∈Icc t (t+1) := ⟨hs.1.le,hs.2.le⟩
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hg x hx).differentiableAt)
    (fun x hx => by rw [(hg x hx).deriv,Real.norm_eq_abs]; exact hh x hx)
    (convex_Icc t (t+1)) (show t∈Icc t (t+1) by constructor <;> linarith) hs'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hd
  have hds : |g s-g t|≤M := hd.trans (by nlinarith only [hM,hs.2.le])
  have hgs : |g s|≤2*E := by
    rw [he']
    have h := abs_sub (f (t+1)-C) (f t-C)
    have heq : (f (t+1)-C)-(f t-C)=f (t+1)-f t := by ring
    rw [heq] at h
    linarith only [h,ha,hb]
  have ht := abs_sub (g s) (g s-g t)
  rw [sub_sub_cancel] at ht
  linarith only [ht,hgs,hds]

theorem abs_le_exp_of_weighted_bound {δ C t x z : ℝ} (hδ : 0≤δ) (hC : 0≤C)
    (htx : t≤x) (hz : Real.exp (δ*x)*|z|≤C) : |z|≤C*Real.exp (-δ*t) := by
  have he : Real.exp (-δ*x)*Real.exp (δ*x)=1 := by
    rw [← Real.exp_add,show -δ*x+δ*x=0 by ring,Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_left hz (Real.exp_pos (-δ*x)).le
  have hx : |z|≤C*Real.exp (-δ*x) := by
    calc
      _ = (Real.exp (-δ*x)*Real.exp (δ*x))*|z| := by rw [he,one_mul]
      _ = Real.exp (-δ*x)*(Real.exp (δ*x)*|z|) := by ring
      _ ≤ Real.exp (-δ*x)*C := hm
      _ = _ := by ring
  exact hx.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr htx)])) hC)

end Steklov.Realization.Analytic
