module

public import SteklovLean.Realization.Analytic.FilledZeroUniqueness

@[expose] public section

/-! Actual classification of bounded solutions of the flat homogeneous
radial ODE on the closed half-line, proved from derivative identities. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set

theorem halfLine_flat_homogeneous_representation {F G H : ℝ → ℝ} {k a t : ℝ}
    (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (G x) (Ici a) x)
    (hG : ∀ x ∈ Ici a, HasDerivWithinAt G (H x) (Ici a) x)
    (heq : ∀ x ∈ Ici a, H x=k^2*F x) (ht : a≤t) :
    2*k*F t=(G a+k*F a)*Real.exp (k*(t-a))+(k*F a-G a)*Real.exp (-k*(t-a)) := by
  have hep (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (k*(y-a))) (k*Real.exp (k*(x-a))) x := by
    convert! (Real.hasDerivAt_exp (k*(x-a))).comp x (((hasDerivAt_id x).sub_const a).const_mul k) using 1 <;> ring
  have hem (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-k*(y-a))) (-k*Real.exp (-k*(x-a))) x := by
    convert! (Real.hasDerivAt_exp (-k*(x-a))).comp x (((hasDerivAt_id x).sub_const a).const_mul (-k)) using 1 <;> ring
  have hA := constant_on_halfLine_of_zero_derivative
    (f := fun x => (G x+k*F x)*Real.exp (-k*(x-a))) (a := a) (t := t) (by
      intro x hx
      apply (((hG x hx).add ((hF x hx).const_mul k)).mul (hem x).hasDerivWithinAt).congr_deriv
      rw [heq x hx]
      simp only [Pi.add_apply,Pi.sub_apply]
      ring) ht
  have hB := constant_on_halfLine_of_zero_derivative
    (f := fun x => (k*F x-G x)*Real.exp (k*(x-a))) (a := a) (t := t) (by
      intro x hx
      apply ((((hF x hx).const_mul k).sub (hG x hx)).mul (hep x).hasDerivWithinAt).congr_deriv
      rw [heq x hx]
      simp only [Pi.add_apply,Pi.sub_apply]
      ring) ht
  simp only [sub_self,mul_zero,Real.exp_zero,mul_one] at hA hB
  have he : Real.exp (k*(t-a))*Real.exp (-k*(t-a))=1 := by
    rw [← Real.exp_add,show k*(t-a)+(-k*(t-a))=0 by ring,Real.exp_zero]
  have hA' := congrArg (fun x : ℝ => x*Real.exp (k*(t-a))) hA
  have hB' := congrArg (fun x : ℝ => x*Real.exp (-k*(t-a))) hB
  have heA := congrArg (fun x : ℝ => (G t+k*F t)*x) he
  have heB := congrArg (fun x : ℝ => (k*F t-G t)*x) he
  nlinarith only [hA',hB',heA,heB]

theorem bounded_halfLine_flat_growing_coefficient {F : ℝ → ℝ} {k a A B M : ℝ}
    (hk : 0<k) (hrep : ∀ t : ℝ, a≤t → F t=A*Real.exp (k*(t-a))+B*Real.exp (-k*(t-a)))
    (hbound : ∀ t : ℝ, a≤t → |F t|≤M) : A=0 := by
  by_contra hA
  have hA0 : 0 < |A| := abs_pos.mpr hA
  let R := (M+|B|+1)/|A|
  let T := a+max 0 (R/k)
  have haT : a≤T := by dsimp [T]; exact le_add_of_nonneg_right (le_max_left _ _)
  have hRT : R≤k*(T-a) := by
    have h := (div_le_iff₀ hk).mp (le_max_right 0 (R/k))
    dsimp [T]
    nlinarith only [h]
  have he0 : Real.exp (-k*(T-a))≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [hk.le,haT])
  have he1 : R≤Real.exp (k*(T-a)) := by linarith [Real.add_one_le_exp (k*(T-a))]
  have hb : |A| *Real.exp (k*(T-a))≤M+|B| := by
    have h := abs_sub (F T) (B*Real.exp (-k*(T-a)))
    rw [hrep T haT,add_sub_cancel_right,abs_mul,abs_of_pos (Real.exp_pos _),abs_mul,
      abs_of_pos (Real.exp_pos _)] at h
    have hm := mul_le_mul_of_nonneg_left he0 (abs_nonneg B)
    have hboundT := hbound T haT
    rw [hrep T haT] at hboundT
    linarith only [h,hboundT,hm]
  have hlarge := mul_le_mul_of_nonneg_left he1 hA0.le
  have hR : |A| *R=M+|B|+1 := by dsimp [R]; field_simp
  nlinarith only [hb,hlarge,hR]

theorem bounded_halfLine_flat_homogeneous {F G H : ℝ → ℝ} {k a M : ℝ}
    (hk : 0<k) (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (G x) (Ici a) x)
    (hG : ∀ x ∈ Ici a, HasDerivWithinAt G (H x) (Ici a) x)
    (heq : ∀ x ∈ Ici a, H x=k^2*F x) (hbound : ∀ t : ℝ, a≤t → |F t|≤M) :
    ∀ t : ℝ, a≤t → F t=F a*Real.exp (-k*(t-a)) := by
  have hrep := fun t ht => halfLine_flat_homogeneous_representation hF hG heq (t := t) ht
  have hA := bounded_halfLine_flat_growing_coefficient (F := fun t => 2*k*F t) (M := |2*k| * M) hk hrep
    (fun t ht => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound t ht) (abs_nonneg (2*k)))
  intro t ht
  have h := hrep t ht
  rw [hA,zero_mul,zero_add] at h
  have hk0 : k≠0 := hk.ne'
  have he : k*F a-G a=2*k*F a := by linarith only [hA]
  rw [he] at h
  exact (mul_left_cancel₀ (show 2*k≠0 by positivity) (by nlinarith only [h]))

end Steklov.Realization.Analytic
