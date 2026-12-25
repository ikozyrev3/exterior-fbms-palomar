module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! The real finite-difference derivative estimate at an arbitrary positive
interval length, retaining the scale in both error terms. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

theorem interval_first_derivative_bound {f g h : ℝ → ℝ} {t l C E M : ℝ}
    (hl : 0<l) (hM : 0≤M) (hf : ∀ x ∈ Icc t (t+l), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc t (t+l), HasDerivAt g (h x) x)
    (ha : |f t-C|≤E) (hb : |f (t+l)-C|≤E)
    (hh : ∀ x ∈ Icc t (t+l), |h x|≤M) : |g t|≤2*E/l+M*l := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g (by linarith : t<t+l)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x ⟨hx.1.le,hx.2.le⟩)
  have he' : g s=(f (t+l)-f t)/l := by simpa using he
  have hs' : s∈Icc t (t+l) := ⟨hs.1.le,hs.2.le⟩
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hg x hx).differentiableAt)
    (fun x hx => by rw [(hg x hx).deriv,Real.norm_eq_abs]; exact hh x hx)
    (convex_Icc t (t+l)) (show t∈Icc t (t+l) by constructor <;> linarith) hs'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hd
  have hds : |g s-g t|≤M*l := hd.trans (by nlinarith only [hM,hs.2.le])
  have hgs : |g s|≤2*E/l := by
    rw [he',abs_div,abs_of_pos hl]
    apply (div_le_div_iff_of_pos_right hl).mpr
    have h := abs_sub (f (t+l)-C) (f t-C)
    have heq : (f (t+l)-C)-(f t-C)=f (t+l)-f t := by ring
    rw [heq] at h
    linarith only [h,ha,hb]
  have ht := abs_sub (g s) (g s-g t)
  rw [sub_sub_cancel] at ht
  linarith only [ht,hgs,hds]

end Steklov.Realization.Analytic
