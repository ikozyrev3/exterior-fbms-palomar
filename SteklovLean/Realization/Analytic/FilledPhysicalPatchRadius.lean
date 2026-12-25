module

public import SteklovLean.Realization.Analytic.FilledPhysicalScaledPatch

@[expose] public section

/-! Restoring the article radius from the interpolation radius R/8 in
an actual physical C2,alpha norm, with an explicit absolute factor. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledPhysicalScaledPatchC2Norm_eight_le (d : ℝ) {k r : ℝ} (hk : 0<k)
    (hr : 0≤r) (base : ℝ×ℝ) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (Z : Set (filledDoublingComplexEndDomain d k base))
    (E : FilledC2HolderJet (filledDoublingA d) α) :
    filledPhysicalScaledPatchC2Norm d hk base (8*r) Z E≤
      512*filledPhysicalScaledPatchC2Norm d hk base r Z E := by
  let Q := fun (i : Fin 6) (n : ℕ) => sourceRestriction Z
    (filledPhysicalCoordinateSource d hk base n (E.val i))
  have hV (i : Fin 6) (n : ℕ) (hn : n≤2) :
      (8*r)^n*‖values (Q i n)‖≤512*(r^n*‖values (Q i n)‖) := by
    have hp : (8 : ℝ)^n≤512 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤8) hn).trans (by norm_num : (8 : ℝ)^2≤512)
    calc
      _ = (8 : ℝ)^n*(r^n*‖values (Q i n)‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  have hpow : (8 : ℝ)^(α : ℝ)≤8 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤8) hα1).trans_eq (by rw [Real.rpow_one])
  have hH (i : Fin 6) : (8*r)^2*(8*r)^(α : ℝ)*‖quotient (Q i 2)‖≤
      512*(r^2*r^(α : ℝ)*‖quotient (Q i 2)‖) := by
    calc
      _ = (64*(8 : ℝ)^(α : ℝ))*(r^2*r^(α : ℝ)*‖quotient (Q i 2)‖) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ)≤8) hr]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : 64*(8 : ℝ)^(α : ℝ)≤512) (by positivity)
  unfold filledPhysicalScaledPatchC2Norm
  dsimp only
  linarith [hV 0 0 (by omega),hV 1 1 (by omega),hV 2 1 (by omega),
    hV 3 2 le_rfl,hV 4 2 le_rfl,hV 5 2 le_rfl,hH 3,hH 4,hH 5]

end Steklov.Realization.Analytic
