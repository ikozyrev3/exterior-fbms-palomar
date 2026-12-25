module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Second derivative interpolation on forward intervals, including a closed
half-line boundary. The value bound is local and the modulus is quantitative. -/
namespace Steklov.Realization.Analytic.Holder
open Set

theorem second_derivative_forward_modulus_bound {f g k : ℝ → ℝ} {a A B t h : ℝ}
    (ht : a≤t) (hh : 0<h) (hB : 0≤B)
    (hf : ∀ x, a≤x → HasDerivWithinAt f (g x) (Ici a) x)
    (hg : ∀ x, a≤x → HasDerivWithinAt g (k x) (Ici a) x)
    (hvalue : ∀ x∈Icc t (t+2*h), |f x|≤A)
    (hmod : ∀ x∈Icc t (t+2*h), |k x-k t|≤B) :
    h^2*|k t|≤4*A+12*B*h^2 := by
  let J := Icc t (t+2*h)
  let Q := fun x : ℝ => g x-g t-(x-t)*k t
  let E := fun x : ℝ => f x-f t-(x-t)*g t-((x-t)^2/2)*k t
  have hsub : J⊆Ici a := fun x hx => ht.trans hx.1
  have hstart : t∈J := ⟨le_rfl,by linarith⟩
  have hdist (x : ℝ) (hx : x∈J) : |x-t|≤2*h := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hQder (x : ℝ) (hx : x∈J) : HasDerivWithinAt Q (k x-k t) J x := by
    have h := ((hg x (hsub hx)).mono hsub).sub_const (g t)
    convert! h.sub ((((hasDerivAt_id x).sub_const t).mul_const (k t)).hasDerivWithinAt) using 1 <;>
      simp only [one_mul]
  have hQ (x : ℝ) (hx : x∈J) : |Q x|≤B*(2*h) := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hQder
      (fun y hy => by simpa only [Real.norm_eq_abs] using hmod y hy)
      (convex_Icc t (t+2*h)) hstart hx
    have hqt : Q t=0 := by simp [Q]
    rw [hqt,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hdist x hx) hB)
  have hEder (x : ℝ) (hx : x∈J) : HasDerivWithinAt E (Q x) J x := by
    have h := (((hf x (hsub hx)).mono hsub).sub_const (f t)).sub
      ((((hasDerivAt_id x).sub_const t).mul_const (g t)).hasDerivWithinAt)
    have hp := ((((hasDerivAt_id x).sub_const t).pow 2).div_const 2).mul_const (k t)
    convert! h.sub hp.hasDerivWithinAt using 1 <;>
      simp only [id_eq,Pi.pow_apply,one_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one] <;> unfold Q <;> ring
  have hE (x : ℝ) (hx : x∈J) : |E x|≤4*B*h^2 := by
    have hb : 0≤B*(2*h) := by positivity
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hEder
      (fun y hy => by simpa only [Real.norm_eq_abs] using hQ y hy)
      (convex_Icc t (t+2*h)) hstart hx
    have het : E t=0 := by simp [E]
    rw [het,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at he
    have hhx := mul_le_mul_of_nonneg_left (hdist x hx) hb
    exact he.trans (hhx.trans_eq (by ring))
  have h1 : t+h∈J := ⟨by linarith,by linarith⟩
  have h2 : t+2*h∈J := ⟨by linarith,le_rfl⟩
  have hf0 := abs_le.mp (hvalue t hstart)
  have hf1 := abs_le.mp (hvalue (t+h) h1)
  have hf2 := abs_le.mp (hvalue (t+2*h) h2)
  have he1 := abs_le.mp (hE (t+h) h1)
  have he2 := abs_le.mp (hE (t+2*h) h2)
  have hid : h^2*k t=f (t+2*h)-2*f (t+h)+f t-E (t+2*h)+2*E (t+h) := by
    dsimp only [E]
    ring
  have hab : |h^2*k t|≤4*A+12*B*h^2 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  simpa only [abs_mul,abs_of_nonneg (sq_nonneg h)] using hab

theorem second_derivative_forward_holder_bound {f g k : ℝ → ℝ} {a A H t h α : ℝ}
    (ht : a≤t) (hh : 0<h) (hH : 0≤H) (hα : 0≤α)
    (hf : ∀ x, a≤x → HasDerivWithinAt f (g x) (Ici a) x)
    (hg : ∀ x, a≤x → HasDerivWithinAt g (k x) (Ici a) x)
    (hvalue : ∀ x∈Icc t (t+2*h), |f x|≤A)
    (hholder : ∀ x∈Icc t (t+2*h), |k x-k t|≤H*|x-t|^α) :
    h^2*|k t|≤4*A+12*H*h^2*(2*h)^α := by
  have he := second_derivative_forward_modulus_bound ht hh
    (mul_nonneg hH (Real.rpow_nonneg (by positivity : (0 : ℝ)≤2*h) α)) hf hg hvalue (by
      intro x hx
      have hd : |x-t|≤2*h := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      exact (hholder x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hd hα) hH))
  exact he.trans_eq (by ring)

end Steklov.Realization.Analytic.Holder
