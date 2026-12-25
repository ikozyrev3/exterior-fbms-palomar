module

public import SteklovLean.Realization.Analytic.FilledForcingWeightPolynomialBound
public import SteklovLean.Realization.Analytic.FilledPeriodizedForcingExplicitNorm

@[expose] public section

/-! The entire genuine forcing norm, including physical scale conversion,
has an explicit polynomial d-loss on truncated doubling heights. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledForcingPolynomialConstant (L : ℝ) : ℝ :=
  (24*(3*(3+articleOmegaLogProfileBound 1))*(3*Real.exp (L+8))^3)*(6*Real.exp L)

theorem filledForcingPolynomialConstant_pos (L : ℝ) : 0<filledForcingPolynomialConstant L := by
  unfold filledForcingPolynomialConstant
  positivity [articleOmegaLogProfileBound_nonneg 1]

theorem filledDoublingScale_rpow_truncated {d L : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1)
    (t0 : Ici (filledDoublingA d)) (ht : t0.val≤filledDoublingT d+L) :
    (2*filledDoublingScale d t0.val)^(α : ℝ)≤(6*Real.exp L)*(1/|d|)^10 := by
  have hk1 : 1≤2*filledDoublingScale d t0.val := by
    have h := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0.le hd t0.property)
    linarith
  have hp : (2*filledDoublingScale d t0.val)^(α : ℝ)≤2*filledDoublingScale d t0.val := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1 hα1
  have hs := (filledDoublingScale_truncated_bound hd0 hd t0.property ht).2
  linarith

theorem filledPeriodizedCylinderForcing_polynomial_norm_bound {d δ R L : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ0 : 0≤δ) (hδ1 : δ≤1) (hα1 : (α : ℝ)≤1)
    (t0 : Ici (filledDoublingA d)) (ht : t0.val≤filledDoublingT d+L)
    (θ0 : ℝ) (hR : 0<R) (hR1 : R≤1)
    (q : Source ℂ α) (hq : ∀ z, 4≤‖z‖ → values q z=0)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p) :
    ‖G‖≤filledForcingPolynomialConstant L*(1/|d|)^40*sourceScaledHolderNorm R q/R^(α : ℝ) := by
  have hk := filledDoublingScale_pos hd0.le hd t0.property
  have hS : 0≤sourceScaledHolderNorm R q := by rw [sourceScaledHolderNorm_eq]; positivity
  have hB := filledForcingMultiplierNormBound_truncated hd0 hd hδ0 hδ1 t0 ht
  have hp := filledDoublingScale_rpow_truncated hd0 hd hα1 t0 ht
  have hC : 0≤24*((3*(3+articleOmegaLogProfileBound 1))*(3*Real.exp (L+8))^3*(1/|d|)^30) := by
    positivity [articleOmegaLogProfileBound_nonneg 1]
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ)≤24)) hp
    (Real.rpow_nonneg (by positivity : (0 : ℝ)≤2*filledDoublingScale d t0.val) _) hC
  have hnorm := filledPeriodizedCylinderForcing_explicit_norm_bound hd0.le hd hδ0 hα1 t0 θ0 hR hR1 q hq G hG
  calc
    _ ≤ (24*filledForcingMultiplierNormBound δ (t0.val+8))*sourceScaledHolderNorm R q/
        (R/(2*filledDoublingScale d t0.val))^(α : ℝ) := hnorm
    _ = ((24*filledForcingMultiplierNormBound δ (t0.val+8))*
        (2*filledDoublingScale d t0.val)^(α : ℝ))*sourceScaledHolderNorm R q/R^(α : ℝ) := by
      rw [Real.div_rpow hR.le (by positivity : (0 : ℝ)≤2*filledDoublingScale d t0.val)]
      field_simp [Real.rpow_pos_of_pos hR (α : ℝ),Real.rpow_pos_of_pos (by positivity : 0<2*filledDoublingScale d t0.val) (α : ℝ)]
    _ ≤ (24*((3*(3+articleOmegaLogProfileBound 1))*(3*Real.exp (L+8))^3*(1/|d|)^30)*
        ((6*Real.exp L)*(1/|d|)^10))*sourceScaledHolderNorm R q/R^(α : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hS) (Real.rpow_nonneg hR.le _)
    _ = _ := by unfold filledForcingPolynomialConstant; ring

end Steklov.Realization.Analytic
