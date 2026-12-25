module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! A closed half-line weighted first derivative estimate from actual
within derivatives and weighted bounds of the value and second field. -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set

theorem weighted_forward_first_derivative_bound {a δ M H : ℝ} (hδ : 0≤δ)
    (hM : 0≤M) (hH : 0≤H) (f g h : ℝ→ℝ)
    (hf : ∀ x, a≤x → HasDerivWithinAt f (g x) (Ici a) x)
    (hg : ∀ x, a≤x → HasDerivWithinAt g (h x) (Ici a) x)
    (hb : ∀ x, a≤x → Real.exp (δ*x)*|f x|≤M)
    (h2 : ∀ x, a≤x → Real.exp (δ*x)*|h x|≤H)
    {t : ℝ} (ht : a≤t) : Real.exp (δ*t)*|g t|≤2*M+H := by
  let E := Real.exp (δ*t)
  have hE : 0<E := Real.exp_pos _
  have hvalue (x : ℝ) (hx : t≤x) : |E*f x|≤M := by
    rw [abs_mul,abs_of_pos hE]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hδ)) (abs_nonneg _)).trans
      (hb x (ht.trans hx))
  have hsecond (x : ℝ) (hx : t≤x) : |E*h x|≤H := by
    rw [abs_mul,abs_of_pos hE]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hδ)) (abs_nonneg _)).trans
      (h2 x (ht.trans hx))
  have hsub : Icc t (t+1) ⊆ Ici a := fun x hx => ht.trans hx.1
  have hgd (x : ℝ) (hx : x∈Icc t (t+1)) : |E*g x-E*g t|≤H := by
    have hm := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun y => E*g y) (f' := fun y => E*h y)
      (a := t) (b := t+1)
      (fun y hy => ((hg y (hsub hy)).const_mul E).mono hsub)
      (C := H) (fun y hy => by
        simpa only [Real.norm_eq_abs] using hsecond y hy.1)
      x hx
    simp only [Real.norm_eq_abs] at hm
    exact hm.trans (by nlinarith [hx.2])
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y => E*f y-(E*g t)*y) (f' := fun y => E*g y-E*g t)
    (a := t) (b := t+1)
    (by
      intro y hy
      simpa only [Pi.sub_apply,mul_one,id_eq] using!
        ((((hf y (hsub hy)).const_mul E).sub
          (((hasDerivAt_id y).const_mul (E*g t)).hasDerivWithinAt)).mono hsub))
    (C := H) (fun y hy => by
      simpa only [Real.norm_eq_abs] using hgd y ⟨hy.1,hy.2.le⟩)
    (t+1) ⟨by linarith,le_rfl⟩
  have halg : (E*f (t+1)-(E*g t)*(t+1))-(E*f t-(E*g t)*t)=
      E*f (t+1)-E*f t-E*g t := by ring
  simp only [halg,Real.norm_eq_abs,show t+1-t=(1 : ℝ) by ring,abs_one,mul_one] at hm
  have heq : E*g t=E*f (t+1)-E*f t-(E*f (t+1)-E*f t-E*g t) := by ring
  have hbound : |E*g t|≤2*M+H := by
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [abs_sub (E*f (t+1)) (E*f t),hvalue (t+1) (by linarith),hvalue t le_rfl])
  simpa only [abs_mul,abs_of_pos hE] using hbound

end Steklov.Realization.Analytic.Holder
