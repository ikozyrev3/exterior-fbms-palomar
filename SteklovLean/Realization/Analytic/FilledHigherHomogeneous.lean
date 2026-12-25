module

public import SteklovLean.Realization.Analytic.FilledHigherGreenCoefficient
public import SteklovLean.Realization.Analytic.FilledZeroUniqueness
public import SteklovLean.Realization.Analytic.NeckZeroBounds

@[expose] public section

/-! Closed-half-line higher-mode fundamental-solution representation, derived
from actual within derivatives and the literal Wronskian. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

theorem filledModeGrowing_wronskian (k a t : ℝ) :
    filledModeGrowingDerivative k a t*filledModeDecaying k a t-
      filledModeGrowing k a t*filledModeDecayingDerivative k a t=2*k*(k^2-1) := by
  have h := filledModeRobin_wronskian k 0 0 a t
  unfold filledModeRobinDerivative filledModeRobin at h
  nlinarith only [h]

theorem halfLine_higher_homogeneous_representation {F G H : ℝ → ℝ} {k a t : ℝ}
    (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (G x) (Ici a) x)
    (hG : ∀ x ∈ Ici a, HasDerivWithinAt G (H x) (Ici a) x)
    (heq : ∀ x ∈ Ici a, H x=(k^2-2*neckPotential x)*F x) (ht : a≤t) :
    (2*k*(k^2-1))*F t=
      (G a*filledModeDecaying k a a-F a*filledModeDecayingDerivative k a a)*filledModeGrowing k a t+
      (filledModeGrowingDerivative k a a*F a-filledModeGrowing k a a*G a)*filledModeDecaying k a t := by
  have hA := constant_on_halfLine_of_zero_derivative
    (f := fun x => G x*filledModeDecaying k a x-F x*filledModeDecayingDerivative k a x)
    (a := a) (t := t) (by
      intro x hx
      apply (((hG x hx).mul (hasDerivAt_filledModeDecaying k a x).hasDerivWithinAt).sub
        ((hF x hx).mul (hasDerivAt_filledModeDecayingDerivative k a x).hasDerivWithinAt)).congr_deriv
      rw [heq x hx]
      ring) ht
  have hB := constant_on_halfLine_of_zero_derivative
    (f := fun x => filledModeGrowingDerivative k a x*F x-filledModeGrowing k a x*G x)
    (a := a) (t := t) (by
      intro x hx
      apply (((hasDerivAt_filledModeGrowingDerivative k a x).hasDerivWithinAt.mul (hF x hx)).sub
        ((hasDerivAt_filledModeGrowing k a x).hasDerivWithinAt.mul (hG x hx))).congr_deriv
      rw [heq x hx]
      ring) ht
  have hw := congrArg (fun z : ℝ => z*F t) (filledModeGrowing_wronskian k a t)
  have hAt := congrArg (fun z : ℝ => z*filledModeGrowing k a t) hA
  have hBt := congrArg (fun z : ℝ => z*filledModeDecaying k a t) hB
  nlinarith only [hw,hAt,hBt]

theorem filledHigher_fields_growth_bounds {k a t : ℝ} (hk : 2≤k) (ht : a≤t) :
    1+k*(t-a)≤filledModeGrowing k a t ∧ |filledModeDecaying k a t|≤k+1 := by
  have hk0 : 0≤k := by linarith
  have hz := abs_zeroField_le t
  have he := Real.add_one_le_exp (k*(t-a))
  have hcoef : 1≤k-zeroField t := by have h := le_abs_self (zeroField t); linarith only [hk,hz,h]
  constructor
  · rw [filledModeGrowing_eq]
    have hm := mul_le_mul_of_nonneg_left hcoef (Real.exp_pos (k*(t-a))).le
    nlinarith only [he,hm]
  · have hb := abs_filledModeDecaying_bound (show 1≤k by linarith) a t
    have hexp : Real.exp (-k*(t-a))≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [hk0,ht])
    exact hb.trans ((mul_le_mul_of_nonneg_left hexp (by linarith : 0≤k+1)).trans_eq (mul_one _))

theorem bounded_halfLine_higher_growing_coefficient {F : ℝ → ℝ} {k a A B M : ℝ}
    (hk : 2≤k)
    (hrep : ∀ t : ℝ, a≤t → F t=A*filledModeGrowing k a t+B*filledModeDecaying k a t)
    (hbound : ∀ t : ℝ, a≤t → |F t|≤M) : A=0 := by
  by_contra hA
  have hA0 : 0 < |A| := abs_pos.mpr hA
  have hk0 : 0<k := by linarith
  let R := (M+|B| *(k+1)+1)/|A|
  let T := a+max 0 (R/k)
  have haT : a≤T := by dsimp [T]; exact le_add_of_nonneg_right (le_max_left _ _)
  have hRT : R≤k*(T-a) := by
    have h := (div_le_iff₀ hk0).mp (le_max_right 0 (R/k))
    dsimp [T]
    nlinarith only [h]
  obtain ⟨hg,hy⟩ := filledHigher_fields_growth_bounds hk haT
  have hP0 : 0≤filledModeGrowing k a T := by nlinarith only [hg,mul_nonneg hk0.le (sub_nonneg.mpr haT)]
  have hB := mul_le_mul_of_nonneg_left hy (abs_nonneg B)
  have htri := abs_sub (F T) (B*filledModeDecaying k a T)
  have heq : F T-B*filledModeDecaying k a T=A*filledModeGrowing k a T := by rw [hrep T haT]; ring
  rw [heq,abs_mul,abs_mul,abs_of_nonneg hP0] at htri
  have hRP : R≤filledModeGrowing k a T := by nlinarith only [hRT,hg]
  have hlarge := mul_le_mul_of_nonneg_left hRP hA0.le
  have hR : |A| *R=M+|B| *(k+1)+1 := by dsimp [R]; field_simp
  nlinarith only [htri,hB,hbound T haT,hlarge,hR]

end Steklov.Realization.Analytic
