module

public import SteklovLean.Realization.Analytic.Holder.ClosedIntervalInteriorDerivative
public import SteklovLean.Realization.Analytic.NeckFirstEndValues

@[expose] public section

/-! # First source/gauge uniqueness with only genuine interior derivative pairs -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

def closedFirstA (F G : ℝ → ℝ) (t : ℝ) : ℝ := firstGrowingDerivative t*F t-firstGrowing t*G t

def closedFirstB (F G : ℝ → ℝ) (t : ℝ) : ℝ := firstField t*G t-firstDerivative t*F t

theorem constant_on_neck_of_interior {S : ℝ} (hS : 0 ≤ S) {F : ℝ → ℝ}
    (hF : Continuous F) (hd : ∀ t ∈ Ioo (-S) S, HasDerivAt F 0 t)
    {t : ℝ} (ht : t ∈ Icc (-S) S) : F t = F 0 := by
  have hw (x : ℝ) (hx : x ∈ Icc (-S) S) :=
    hasDerivWithinAt_of_continuous_interior (show -S ≤ S by linarith) hF continuous_const hd ⟨x,hx⟩
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hw
    (fun x hx => le_refl ‖(0 : ℝ)‖) (convex_Icc (-S) S)
    (show (0 : ℝ) ∈ Icc (-S) S by constructor <;> linarith) ht
  have hz : ‖F t-F 0‖ ≤ 0 := by simpa only [norm_zero,zero_mul] using hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

theorem closed_first_homogeneous_representation {S : ℝ} (hS : 0 ≤ S) {F G H : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hdF : ∀ t ∈ Ioo (-S) S, HasDerivAt F (G t) t)
    (hdG : ∀ t ∈ Ioo (-S) S, HasDerivAt G (H t) t)
    (heq : ∀ t ∈ Ioo (-S) S, H t+(2*neckPotential t-1)*F t = 0)
    {t : ℝ} (ht : t ∈ Icc (-S) S) :
    F t = F 0*firstField t+(G 0/2)*firstGrowing t := by
  have hcY : Continuous firstGrowing := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_firstGrowing x).continuousAt
  have hcY' : Continuous firstGrowingDerivative := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_firstGrowingDerivative x).continuousAt
  have hcy : Continuous firstField := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_firstField x).continuousAt
  have hcy' : Continuous firstDerivative := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_firstDerivative x).continuousAt
  have hA := constant_on_neck_of_interior hS ((hcY'.mul hF).sub (hcY.mul hG)) (t := t) (by
    intro x hx
    apply (((hasDerivAt_firstGrowingDerivative x).mul (hdF x hx)).sub
      ((hasDerivAt_firstGrowing x).mul (hdG x hx))).congr_deriv
    have he := congrArg (fun v : ℝ => firstGrowing x*v) (heq x hx)
    nlinarith only [he]) ht
  have hB := constant_on_neck_of_interior hS ((hcy.mul hG).sub (hcy'.mul hF)) (t := t) (by
    intro x hx
    apply (((hasDerivAt_firstField x).mul (hdG x hx)).sub
      ((hasDerivAt_firstDerivative x).mul (hdF x hx))).congr_deriv
    have he := congrArg (fun v : ℝ => firstField x*v) (heq x hx)
    nlinarith only [he]) ht
  change closedFirstA F G t = closedFirstA F G 0 at hA
  change closedFirstB F G t = closedFirstB F G 0 at hB
  have hA0 : closedFirstA F G 0 = 2*F 0 := by
    norm_num [closedFirstA,firstGrowingDerivative,firstDerivative,firstField,firstGrowing,zeroField]
  have hB0 : closedFirstB F G 0 = G 0 := by simp [closedFirstB,firstDerivative,zeroField]
  rw [hA0] at hA
  rw [hB0] at hB
  have hAF := congrArg (fun x : ℝ => x*firstField t) hA
  have hBG := congrArg (fun x : ℝ => x*firstGrowing t) hB
  have hw := congrArg (fun x : ℝ => x*F t) (first_wronskian t)
  dsimp [closedFirstA,closedFirstB] at hAF hBG
  nlinarith only [hAF,hBG,hw]

theorem closed_first_projected_representation (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 ≤ S)
    {F G H : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hdF : ∀ t ∈ Ioo (-S) S, HasDerivAt F (G t) t)
    (hdG : ∀ t ∈ Ioo (-S) S, HasDerivAt G (H t) t) (z : ℝ)
    (heq : ∀ t ∈ Ioo (-S) S, H t+(2*neckPotential t-1)*F t = z*fullCoreSource χ t)
    {t : ℝ} (ht : t ∈ Icc (-S) S) :
    F t = F 0*firstField t+(G 0/2)*firstGrowing t+z*firstCoreCauchy χ t := by
  let V := fun x => F x-z*firstCoreCauchy χ x
  let R := fun x => G x-z*firstCauchyDerivative (fullCoreSource χ) x
  let Q := fun x => H x-z*(fullCoreSource χ x+(1-2*neckPotential x)*firstCoreCauchy χ x)
  have hV : Continuous V := hF.sub ((firstCoreCauchy_c2 χ).continuous.const_mul z)
  have hR : Continuous R := hG.sub ((continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_firstCauchyDerivative (continuous_fullCoreSource χ) x).continuousAt).const_mul z)
  have hdV : ∀ x ∈ Ioo (-S) S, HasDerivAt V (R x) x := by
    intro x hx
    exact (hdF x hx).sub ((hasDerivAt_firstCauchy (continuous_fullCoreSource χ) x).const_mul z)
  have hdR : ∀ x ∈ Ioo (-S) S, HasDerivAt R (Q x) x := by
    intro x hx
    exact (hdG x hx).sub ((hasDerivAt_firstCauchyDerivative (continuous_fullCoreSource χ) x).const_mul z)
  have heV : ∀ x ∈ Ioo (-S) S, Q x+(2*neckPotential x-1)*V x = 0 := by
    intro x hx
    dsimp [Q,V]
    linear_combination heq x hx
  have hrep := closed_first_homogeneous_representation hS hV hR hdV hdR heV ht
  have hD0 : firstCauchyDerivative (fullCoreSource χ) 0 = 0 := by simp [firstCauchyDerivative,firstCauchyA,firstCauchyB]
  have hV0 : V 0 = F 0 := by simp only [V,(firstCoreCauchy_waist χ).1,mul_zero,sub_zero]
  have hR0 : R 0 = G 0 := by simp only [R,hD0,mul_zero,sub_zero]
  rw [hV0,hR0] at hrep
  dsimp [V] at hrep
  linarith only [hrep]

theorem closed_first_projected_zero_of_zero_data (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 < S)
    {F G H : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hdF : ∀ t ∈ Ioo (-S) S, HasDerivAt F (G t) t)
    (hdG : ∀ t ∈ Ioo (-S) S, HasDerivAt G (H t) t) (z : ℝ)
    (heq : ∀ t ∈ Ioo (-S) S, H t+(2*neckPotential t-1)*F t = z*fullCoreSource χ t)
    (hgauge : F 0 = 0) (hl : F (-S) = 0) (hr : F S = 0) :
    z = 0 ∧ ∀ t ∈ Icc (-S) S, F t = 0 := by
  have hs0 : 0 ≤ S := by linarith
  have hL := closed_first_projected_representation χ hs0 hF hG hdF hdG z heq (t := -S) ⟨le_rfl,by linarith⟩
  have hR := closed_first_projected_representation χ hs0 hF hG hdF hdG z heq (t := S) ⟨by linarith,le_rfl⟩
  rw [hl,hgauge,zero_mul,zero_add,firstGrowing_neg,firstCoreCauchy_even χ S] at hL
  rw [hr,hgauge,zero_mul,zero_add] at hR
  have hzW : z*firstCoreCauchy χ S = 0 := by linarith only [hL,hR]
  have hz : z = 0 := (mul_eq_zero.mp hzW).resolve_right (firstCoreCauchy_pos χ hS).ne'
  have hg : (G 0/2)*firstGrowing S = 0 := by rw [hz,zero_mul,add_zero] at hR; exact hR.symm
  have hg0 : G 0/2 = 0 := (mul_eq_zero.mp hg).resolve_right (firstGrowing_pos (by linarith)).ne'
  refine ⟨hz,?_⟩
  intro t ht
  rw [closed_first_projected_representation χ hs0 hF hG hdF hdG z heq ht,hgauge,hg0,hz]
  ring

end Steklov.Realization.Analytic.Neck
