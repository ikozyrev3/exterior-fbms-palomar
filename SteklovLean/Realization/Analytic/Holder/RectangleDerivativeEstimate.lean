module

public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Rectangle estimates from actual coordinate derivatives. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set

/-- A finite difference approximates a derivative when that derivative varies by at most `E`
on the interval. No differentiability of the derivative is required. -/
theorem abs_forwardDifference_sub_le {f g : ℝ → ℝ} {a h E : ℝ} (hh : 0 < h)
    (hd : ∀ x ∈ Icc a (a+h), HasDerivAt f (g x) x)
    (hb : ∀ x ∈ Icc a (a+h), |g x-g a| ≤ E) :
    |(f (a+h)-f a)/h-g a| ≤ E := by
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x => f x-g a*x) (f' := fun x => g x-g a)
    (a := a) (b := a+h)
    (fun x hx => by
      have ht := (hd x hx).sub ((hasDerivAt_id x).const_mul (g a))
      have ht' : HasDerivAt (fun y => f y-g a*y) (g x-g a) x := by
        simpa using! ht
      exact ht'.hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hb x ⟨hx.1,hx.2.le⟩)
    (a+h) ⟨by linarith,le_rfl⟩
  have he : (f (a+h)-g a*(a+h))-(f a-g a*a) =
      ((f (a+h)-f a)/h-g a)*h := by field_simp; ring
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at hm
  nlinarith

/-- Angular finite differences and their genuine radial derivatives control the radial
variation of a mixed derivative. The rectangle has equal positive side lengths. -/
theorem abs_mixed_radial_sub_le {R RR M : ℝ → ℝ → ℝ} {s t θ A B : ℝ}
    (hst : s < t)
    (hθ : ∀ r ∈ Icc s t, ∀ x ∈ Icc θ (θ+(t-s)),
      HasDerivAt (R r) (M r x) x)
    (hr : ∀ r ∈ Icc s t, ∀ x : ℝ, HasDerivAt (fun u => R u x) (RR r x) r)
    (hM : ∀ r ∈ Icc s t, ∀ x ∈ Icc θ (θ+(t-s)),
      |M r x-M r θ| ≤ B)
    (hRR : ∀ r ∈ Icc s t, |RR r (θ+(t-s))-RR r θ| ≤ A) :
    |M t θ-M s θ| ≤ 2*B+A := by
  have hh : 0 < t-s := sub_pos.mpr hst
  let D : ℝ → ℝ := fun r => (R r (θ+(t-s))-R r θ)/(t-s)
  have he (r : ℝ) (hrmem : r ∈ Icc s t) : |D r-M r θ| ≤ B :=
    abs_forwardDifference_sub_le hh (hθ r hrmem) (hM r hrmem)
  have hd (r : ℝ) (hrmem : r ∈ Icc s t) :
      HasDerivAt D ((RR r (θ+(t-s))-RR r θ)/(t-s)) r :=
    ((hr r hrmem _).sub (hr r hrmem _)).div_const _
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hrmem => (hd r hrmem).hasDerivWithinAt)
    (C := A/(t-s)) (fun r hrmem => by
      simp only [Real.norm_eq_abs, abs_div, abs_of_pos hh]
      exact div_le_div_of_nonneg_right (hRR r ⟨hrmem.1,hrmem.2.le⟩) hh.le)
    t ⟨hst.le,le_rfl⟩
  have hm' : |D t-D s| ≤ A := by
    simpa only [Real.norm_eq_abs, div_mul_cancel₀ A (ne_of_gt hh)] using hm
  have ht := he t ⟨hst.le,le_rfl⟩
  have hs := he s ⟨le_rfl,hst.le⟩
  calc
    |M t θ-M s θ| = |-(D t-M t θ)+(D t-D s)+(D s-M s θ)| := by congr 1; ring
    _ ≤ |-(D t-M t θ)|+|D t-D s|+|D s-M s θ| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2*B+A := by rw [abs_neg]; linarith

end Steklov.Realization.Analytic.Holder
