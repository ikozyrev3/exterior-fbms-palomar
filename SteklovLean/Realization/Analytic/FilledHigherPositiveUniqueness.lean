module

public import SteklovLean.Realization.Analytic.FilledHigherHomogeneous
public import SteklovLean.Realization.Analytic.FilledPositiveParameterBounds

@[expose] public section

/-! Bounded higher-mode Robin uniqueness for all positive c; exact
nonresonance replaces the compact-parameter lower bound. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Neck

theorem filledHigher_positive_homogeneous_robin_unique {F G H : ℝ → ℝ} {k c d a M : ℝ}
    (hk : 2≤k) (hc : 0<c)
    (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (G x) (Ici a) x)
    (hG : ∀ x ∈ Ici a, HasDerivWithinAt G (H x) (Ici a) x)
    (heq : ∀ x ∈ Ici a, H x=(k^2-2*neckPotential x)*F x)
    (hrobin : G a-c*F a=0) (hbound : ∀ t : ℝ, a≤t → |F t|≤M) :
    ∀ t : ℝ, a≤t → F t=0 := by
  let D := 2*k*(k^2-1)
  have hrep := fun t ht => halfLine_higher_homogeneous_representation hF hG heq (t := t) ht
  have hA := bounded_halfLine_higher_growing_coefficient (F := fun t => D*F t)
    (M := |D| *M) hk hrep (by
      intro t ht
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound t ht) (abs_nonneg D))
  have hy := filledModeDecaying_robin hw hcritical k
  rw [(hasDerivAt_filledModeDecaying k a a).deriv] at hy
  have hnu := (filledModeDenominator_pos_of_critical (show 1≤k by linarith) hc hcritical).ne'
  have hz : filledModeDenominator k c d*F a=0 := by
    have h := congrArg (fun z : ℝ => z*F a) hy
    have hr := congrArg (fun z : ℝ => z*filledModeDecaying k a a) hrobin
    nlinarith only [h,hA,hr]
  have hf0 : F a=0 := (mul_eq_zero.mp hz).resolve_left hnu
  have hg0 : G a=0 := by rw [hf0] at hrobin; simpa using hrobin
  have hD : D≠0 := by
    dsimp [D]
    have hk0 : 0<k := by linarith
    have hk1 : 0<k^2-1 := by nlinarith only [hk,sq_nonneg (k-2)]
    positivity
  intro t ht
  have h := hrep t ht
  rw [hf0,hg0] at h
  have hz : D*F t=0 := by change (2*k*(k^2-1))*F t=0; nlinarith only [h]
  exact (mul_eq_zero.mp hz).resolve_left hD


end Steklov.Realization.Analytic
