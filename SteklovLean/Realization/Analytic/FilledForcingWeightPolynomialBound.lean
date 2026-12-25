module

public import SteklovLean.Realization.Analytic.FilledForcingWeightMultiplier

@[expose] public section

/-! Polynomial d-loss for the explicit multiplier in the article's
truncated-height regime, with no hidden compact-interval constant. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck Set

theorem filledForcingMultiplierNormBound_le_exp {δ u : ℝ}
    (hδ0 : 0≤δ) (hδ1 : δ≤1) (hu : 0≤u) :
    filledForcingMultiplierNormBound δ u≤
      (3*(3+articleOmegaLogProfileBound 1))*Real.exp (3*u) := by
  have hK := articleOmegaLogProfileBound_nonneg 1
  have he : Real.exp ((δ+2)*u)≤Real.exp (3*u) := Real.exp_le_exp.mpr (by nlinarith)
  unfold filledForcingMultiplierNormBound
  apply max_le
  · have h := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ)≤6)
    nlinarith [Real.exp_pos (3*u),mul_nonneg hK (Real.exp_pos (3*u)).le]
  · have h1 := mul_le_mul_of_nonneg_left he (by linarith : 0≤3*(δ+2+articleOmegaLogProfileBound 1))
    have h2 := mul_le_mul_of_nonneg_right (show 3*(δ+2+articleOmegaLogProfileBound 1)≤
      3*(3+articleOmegaLogProfileBound 1) by linarith) (Real.exp_pos (3*u)).le
    nlinarith

theorem filledForcingMultiplierNormBound_truncated {d δ L : ℝ}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ0 : 0≤δ) (hδ1 : δ≤1)
    (t0 : Ici (filledDoublingA d)) (ht : t0.val≤filledDoublingT d+L) :
    filledForcingMultiplierNormBound δ (t0.val+8)≤
      (3*(3+articleOmegaLogProfileBound 1))*(3*Real.exp (L+8))^3*(1/|d|)^30 := by
  have hu : 0≤t0.val+8 := by
    have ht0 := (filledDoublingA_nonneg hd).trans t0.property
    linarith
  have hc : 0≤3*(3+articleOmegaLogProfileBound 1) := by
    linarith [articleOmegaLogProfileBound_nonneg 1]
  have he := filledDoubling_exp_truncated_bound (t:=t0.val+8) (L:=L+8) hd0 hd (by linarith)
  have he3 : (Real.exp (t0.val+8))^3≤((3*Real.exp (L+8))*(1/|d|)^10)^3 := by
    gcongr
  calc
    _ ≤ (3*(3+articleOmegaLogProfileBound 1))*Real.exp (3*(t0.val+8)) :=
      filledForcingMultiplierNormBound_le_exp hδ0 hδ1 hu
    _ = (3*(3+articleOmegaLogProfileBound 1))*(Real.exp (t0.val+8))^3 := by
      rw [show (3 : ℝ)*(t0.val+8)=((3 : ℕ) : ℝ)*(t0.val+8) by norm_num,Real.exp_nat_mul]
    _ ≤ (3*(3+articleOmegaLogProfileBound 1))*((3*Real.exp (L+8))*(1/|d|)^10)^3 :=
      mul_le_mul_of_nonneg_left he3 hc
    _ = _ := by ring

end Steklov.Realization.Analytic
