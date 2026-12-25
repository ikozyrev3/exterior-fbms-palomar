module

public import SteklovLean.Realization.Analytic.FilledFirstRobinField
public import SteklovLean.Realization.Analytic.FilledZeroUniqueness
public import SteklovLean.Realization.Analytic.NeckFirstBounds

@[expose] public section

/-! Bounded first-mode Robin uniqueness from the actual nondegenerate basis. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

theorem halfLine_first_homogeneous_representation {F G H : ℝ → ℝ} {a t : ℝ}
    (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (G x) (Ici a) x)
    (hG : ∀ x ∈ Ici a, HasDerivWithinAt G (H x) (Ici a) x)
    (heq : ∀ x ∈ Ici a, H x=(1-2*neckPotential x)*F x) (ht : a≤t) :
    2*F t=(G a*firstField a-F a*firstDerivative a)*firstGrowing t+
      (firstGrowingDerivative a*F a-firstGrowing a*G a)*firstField t := by
  have hA := constant_on_halfLine_of_zero_derivative
    (f := fun x => G x*firstField x-F x*firstDerivative x) (a := a) (t := t) (by
      intro x hx
      apply (((hG x hx).mul (hasDerivAt_firstField x).hasDerivWithinAt).sub
        ((hF x hx).mul (hasDerivAt_firstDerivative x).hasDerivWithinAt)).congr_deriv
      rw [heq x hx]
      ring) ht
  have hB := constant_on_halfLine_of_zero_derivative
    (f := fun x => firstGrowingDerivative x*F x-firstGrowing x*G x) (a := a) (t := t) (by
      intro x hx
      apply (((hasDerivAt_firstGrowingDerivative x).hasDerivWithinAt.mul (hF x hx)).sub
        ((hasDerivAt_firstGrowing x).hasDerivWithinAt.mul (hG x hx))).congr_deriv
      rw [heq x hx]
      ring) ht
  have hw := congrArg (fun z : ℝ => z*F t) (first_wronskian t)
  have hAt := congrArg (fun z : ℝ => z*firstGrowing t) hA
  have hBt := congrArg (fun z : ℝ => z*firstField t) hB
  nlinarith only [hw,hAt,hBt]

theorem bounded_halfLine_first_growing_coefficient {F : ℝ → ℝ} {a A B M : ℝ}
    (hrep : ∀ t : ℝ, a≤t → F t=A*firstGrowing t+B*firstField t)
    (hbound : ∀ t : ℝ, a≤t → |F t|≤M) : A=0 := by
  by_contra hA
  have hA0 : 0 < |A| := abs_pos.mpr hA
  let T := max a (max 0 ((M+|B|+1)/|A|))
  have haT : a≤T := le_max_left _ _
  have h0T : 0≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hRT : (M+|B|+1)/|A|≤T := (le_max_right _ _).trans (le_max_right _ _)
  have hlarge := (div_le_iff₀ hA0).mp hRT
  have hg : T≤firstGrowing T := by
    unfold firstGrowing
    have h := Real.self_le_sinh_iff.mpr h0T
    have hp := mul_nonneg h0T (firstField_pos T).le
    linarith only [h,hp]
  have hp : 0≤firstGrowing T := h0T.trans hg
  have hb := mul_le_mul_of_nonneg_left (abs_firstField_le T) (abs_nonneg B)
  have htri := abs_sub (F T) (B*firstField T)
  have heq : F T-B*firstField T=A*firstGrowing T := by rw [hrep T haT]; ring
  rw [heq,abs_mul,abs_mul,abs_of_nonneg hp] at htri
  have hlow := mul_le_mul_of_nonneg_left hg hA0.le
  nlinarith only [hlarge,hb,htri,hlow,hbound T haT]

theorem filledFirst_homogeneous_robin_unique {F G H : ℝ → ℝ} {c a M : ℝ}
    (hc : 0<c) (hw : zeroField a=c)
    (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (G x) (Ici a) x)
    (hG : ∀ x ∈ Ici a, HasDerivWithinAt G (H x) (Ici a) x)
    (heq : ∀ x ∈ Ici a, H x=(1-2*neckPotential x)*F x)
    (hrobin : G a-c*F a=0) (hbound : ∀ t : ℝ, a≤t → |F t|≤M) :
    ∀ t : ℝ, a≤t → F t=0 := by
  have hrep := fun t ht => halfLine_first_homogeneous_representation hF hG heq (t := t) ht
  have hA := bounded_halfLine_first_growing_coefficient (F := fun t => 2*F t)
    (M := 2*M) hrep (by
      intro t ht
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (hbound t ht) (by norm_num))
  have hn := (filledFirstDenominator_pos hc hw).ne'
  have hz : filledFirstDenominator c a*F a=0 := by
    unfold filledFirstDenominator
    have hr := congrArg (fun z : ℝ => z*firstField a) hrobin
    nlinarith only [hA,hr]
  have hf0 : F a=0 := (mul_eq_zero.mp hz).resolve_left hn
  have hg0 : G a=0 := by rw [hf0] at hrobin; simpa using hrobin
  intro t ht
  have h := hrep t ht
  rw [hf0,hg0] at h
  nlinarith only [h]


end Steklov.Realization.Analytic
