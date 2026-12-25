module

public import SteklovLean.Realization.Analytic.FilledForcingWeightBounds
public import SteklovLean.Realization.Analytic.Holder.QuantitativeCompactHeightMultiplier

@[expose] public section

/-! An explicit complete Holder multiplier for the actual compact forcing. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledForcingMultiplierNormBound (δ u : ℝ) : ℝ :=
  max (2*(3*Real.exp ((δ+2)*u)))
    ((δ+2+articleOmegaLogProfileBound 1)*(3*Real.exp ((δ+2)*u)))


theorem exists_filledForcingWeightMultiplier_norm_bound {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hδ : 0≤δ) (hα1 : (α : ℝ)≤1)
    (t0 : Ici (filledDoublingA d)) :
    ∃ w : Source (FilledCylinder (filledDoublingA d)) α,
      (∀ p, values w p=filledPeriodizedForcingWeight d δ (min p.1.val (t0.val+8))) ∧
      ‖w‖≤filledForcingMultiplierNormBound δ (t0.val+8) := by
  have hH : ContDiff ℝ 1 (filledPeriodizedForcingWeight d δ) := by
    unfold filledPeriodizedForcingWeight
    exact (contDiff_const.mul contDiff_id).exp.mul (contDiff_filledNativeToCylinderFactor hd0 hd)
  have hau : filledDoublingA d≤t0.val+8 := by
    have ht : filledDoublingA d≤t0.val := t0.property
    linarith
  have hcoef : 0≤δ+2+articleOmegaLogProfileBound 1 := by
    linarith [articleOmegaLogProfileBound_nonneg 1]
  unfold filledForcingMultiplierNormBound
  refine exists_compactHeightMultiplier_norm_bound hα1 _ hH hau
    (by positivity : (0 : ℝ)≤3*Real.exp ((δ+2)*(t0.val+8)))
    (mul_nonneg hcoef (by positivity : (0 : ℝ)≤3*Real.exp ((δ+2)*(t0.val+8)))) ?_ ?_
    (filledCylinderRadialHeight _) (filledCylinderRadialHeight_lipschitz _) (fun p => p.1.property)
  · intro t ht
    have hw : 0≤filledPeriodizedForcingWeight d δ t := by
      unfold filledPeriodizedForcingWeight filledNativeToCylinderFactor
      positivity
    rw [abs_of_nonneg hw]
    exact filledPeriodizedForcingWeight_le_exp hd0 hd hδ ht.1 ht.2
  · intro t ht
    have h := abs_deriv_filledPeriodizedForcingWeight_le hd0 hd ht.1 (δ:=δ)
    rw [abs_of_nonneg hδ] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (filledPeriodizedForcingWeight_le_exp hd0 hd hδ ht.1 ht.2) hcoef)

end Steklov.Realization.Analytic
