module

public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Derivative interpolation using only forward intervals. The same estimate
therefore applies at a closed half-line boundary without extending the function. -/
namespace Steklov.Realization.Analytic.Holder
open Set

theorem abs_derivative_le_of_halfLine_bounds {f g k : ℝ → ℝ} {a A B t h : ℝ}
    (ht : a ≤ t) (hh : 0 < h) (hB : 0 ≤ B)
    (hf : ∀ x, a ≤ x → HasDerivWithinAt f (g x) (Ici a) x)
    (hg : ∀ x, a ≤ x → HasDerivWithinAt g (k x) (Ici a) x)
    (hvalue : ∀ x, a ≤ x → |f x| ≤ A)
    (hsecond : ∀ x, a ≤ x → |k x| ≤ B) :
    |g t| ≤ 2*A/h+B*h := by
  have hgdiff (x : ℝ) (hx : x ∈ Icc t (t+h)) : |g x-g t| ≤ B*h := by
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => hg z hz) (fun z hz => by simpa only [Real.norm_eq_abs] using hsecond z hz)
      (convex_Ici a) ht (ht.trans hx.1)
    have hxabs : |x-t| ≤ h := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
    exact (show |g x-g t| ≤ B*|x-t| by simpa only [Real.norm_eq_abs] using he).trans
      (mul_le_mul_of_nonneg_left hxabs hB)
  have hres (x : ℝ) (hx : x ∈ Icc t (t+h)) :
      HasDerivWithinAt (fun y => f y-(y-t)*g t) (g x-g t) (Icc t (t+h)) x := by
    have hd := (hf x (ht.trans hx.1)).mono (show Icc t (t+h) ⊆ Ici a from
      fun y hy => ht.trans hy.1)
    convert! hd.sub ((((hasDerivAt_id x).sub_const t).mul_const (g t)).hasDerivWithinAt) using 1 <;>
      simp only [one_mul]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hres
    (fun x hx => by simpa only [Real.norm_eq_abs] using hgdiff x hx)
    (convex_Icc t (t+h)) (show t ∈ Icc t (t+h) from ⟨le_rfl,by linarith⟩)
    (show t+h ∈ Icc t (t+h) from ⟨by linarith,le_rfl⟩)
  have herr : |f (t+h)-f t-h*g t| ≤ B*h*h := by
    convert! he using 1 <;>
      simp only [Real.norm_eq_abs, add_sub_cancel_left, sub_self, zero_mul, sub_zero, abs_of_pos hh] <;>
      congr 1 <;> ring
  have hfabs : |f (t+h)-f t| ≤ 2*A :=
    (abs_sub _ _).trans (by linarith [hvalue (t+h) (by linarith), hvalue t ht])
  have hb : h*|g t| ≤ 2*A+B*h*h := by
    have heq : h*g t = (f (t+h)-f t)-(f (t+h)-f t-h*g t) := by ring
    have hab := abs_sub (f (t+h)-f t) (f (t+h)-f t-h*g t)
    rw [← heq,abs_mul,abs_of_pos hh] at hab
    linarith
  calc
    |g t| ≤ (2*A+B*h*h)/h := (le_div_iff₀ hh).mpr (by nlinarith only [hb])
    _ = 2*A/h+B*h := by field_simp

end Steklov.Realization.Analytic.Holder
