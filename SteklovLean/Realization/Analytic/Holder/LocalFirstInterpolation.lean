module

public import SteklovLean.Realization.Analytic.Holder.OneSidedSecondInterpolation

@[expose] public section

/-! Local first derivatives from values and a second derivative Holder modulus. -/
namespace Steklov.Realization.Analytic.Holder
open Set

theorem first_derivative_forward_second_bound {f g k : ℝ → ℝ} {a A B t h : ℝ}
    (ht : a ≤ t) (hh : 0 < h) (hB : 0 ≤ B)
    (hf : ∀ x, a ≤ x → HasDerivWithinAt f (g x) (Ici a) x)
    (hg : ∀ x, a ≤ x → HasDerivWithinAt g (k x) (Ici a) x)
    (hvalue : ∀ x∈Icc t (t+h), |f x| ≤ A)
    (hsecond : ∀ x∈Icc t (t+h), |k x| ≤ B) :
    h*|g t| ≤ 2*A+B*h^2 := by
  have hgdiff (x : ℝ) (hx : x ∈ Icc t (t+h)) : |g x-g t| ≤ B*h := by
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hg z (ht.trans hz.1)).mono (fun y hy => ht.trans hy.1)) (fun z hz => by simpa only [Real.norm_eq_abs] using hsecond z hz)
      (convex_Icc t (t+h)) (show t∈Icc t (t+h) from ⟨le_rfl,by linarith⟩) hx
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
    (abs_sub _ _).trans (by linarith [hvalue (t+h) ⟨by linarith,le_rfl⟩, hvalue t ⟨le_rfl,by linarith⟩])
  have hb : h*|g t| ≤ 2*A+B*h*h := by
    have heq : h*g t = (f (t+h)-f t)-(f (t+h)-f t-h*g t) := by ring
    have hab := abs_sub (f (t+h)-f t) (f (t+h)-f t-h*g t)
    rw [← heq,abs_mul,abs_of_pos hh] at hab
    linarith
  nlinarith only [hb]

theorem first_derivative_forward_holder_bound {f g k : ℝ → ℝ} {a A H t h α : ℝ}
    (ht : a≤t) (hh : 0<h) (hH : 0≤H) (hα : 0≤α)
    (hf : ∀ x, a≤x → HasDerivWithinAt f (g x) (Ici a) x)
    (hg : ∀ x, a≤x → HasDerivWithinAt g (k x) (Ici a) x)
    (hvalue : ∀ x∈Icc t (t+2*h), |f x|≤A)
    (hholder : ∀ x∈Icc t (t+2*h), |k x-k t|≤H*|x-t|^α) :
    h*|g t|≤6*A+13*H*h^2*(2*h)^α := by
  let B := H*(2*h)^α
  have hB : 0≤B := mul_nonneg hH (Real.rpow_nonneg (by positivity) _)
  have hmod (x : ℝ) (hx : x∈Icc t (t+2*h)) : |k x-k t|≤B := by
    have hd : |x-t|≤2*h := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact (hholder x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hd hα) hH)
  have hs := second_derivative_forward_modulus_bound ht hh hB hf hg hvalue hmod
  have hv := first_derivative_forward_second_bound ht hh
    (add_nonneg (abs_nonneg (k t)) hB) hf hg
    (fun x hx => hvalue x ⟨hx.1,by linarith [hx.2]⟩) (by
      intro x hx
      have he := abs_add_le (k x-k t) (k t)
      have hm := hmod x ⟨hx.1,by linarith [hx.2]⟩
      rw [sub_add_cancel] at he
      linarith)
  dsimp only [B] at hs hv
  nlinarith only [hs,hv]

end Steklov.Realization.Analytic.Holder
