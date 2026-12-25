module

public import SteklovLean.Realization.Analytic.NeckFirstDN
public import SteklovLean.Realization.Analytic.NeckFirstTraceBounds

@[expose] public section

/-! # First-mode exponential outgoing trace error
The universal fixed threshold is firstDNThreshold. The estimates are uniform
in the normalized cutoff and in S above that threshold. The input here is a
pair of real end values; circle Hölder-space reconstruction remains separate.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Interface

theorem exp_first_trace_cancel (S : ℝ) :
    Real.exp (-2 * S) * Real.exp S = Real.exp (-S) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem firstOddDN_error {S : ℝ} (hS : 1 ≤ S) :
    |firstOddDN S - 1| ≤ 28 * (1 + S) * Real.exp (-2 * S) := by
  have hg : 0 < firstGrowing S := firstGrowing_pos (by linarith)
  have heq : firstOddDN S - 1 = (firstGrowingDerivative S - firstGrowing S) / firstGrowing S := by
    unfold firstOddDN
    field_simp
  rw [heq, abs_div, abs_of_pos hg]
  apply (div_le_iff₀ hg).2
  calc
    _ ≤ 7 * (1 + S) * Real.exp (-S) := firstGrowing_derivative_residual (by linarith)
    _ = 28 * (1 + S) * (Real.exp (-2 * S) * Real.exp S) / 4 := by
      rw [exp_first_trace_cancel]
      ring
    _ = (28 * (1 + S) * Real.exp (-2 * S)) * (Real.exp S / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstGrowing_lower hS) (by positivity)

theorem firstEvenDN_error (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) :
    |firstEvenDN χ S - 1| ≤
      (56 + 32 * firstGrowingRatio 1) * (1 + S) * Real.exp (-2 * S) := by
  have hS1 : 1 ≤ S := firstDNThreshold_one_le.trans hS
  have hR := firstGrowingRatio_one_nonneg
  have hw : 0 < firstCoreCauchy χ S :=
    lt_of_lt_of_le (div_pos (Real.exp_pos _) (by positivity)) (firstCoreCauchy_lower χ hS)
  have heq : firstEvenDN χ S - 1 =
      (firstCauchyDerivative (fullCoreSource χ) S - firstCoreCauchy χ S) / firstCoreCauchy χ S := by
    unfold firstEvenDN
    field_simp
  rw [heq, abs_div, abs_of_pos hw]
  apply (div_le_iff₀ hw).2
  calc
    _ ≤ ((7 + 4 * firstGrowingRatio 1) / (4 * Real.pi)) * (1 + S) * Real.exp (-S) :=
      firstCoreCauchy_derivative_residual χ hS1
    _ = ((56 + 32 * firstGrowingRatio 1) * (1 + S) *
        (Real.exp (-2 * S) * Real.exp S)) / (32 * Real.pi) := by
      rw [exp_first_trace_cancel]
      field_simp
      ring
    _ = ((56 + 32 * firstGrowingRatio 1) * (1 + S) * Real.exp (-2 * S)) *
        (Real.exp S / (32 * Real.pi)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstCoreCauchy_lower χ hS) (by positivity)

/-- The required exponential scalar two-end estimate with the actual outgoing
signs. All constants and the threshold are independent of χ. -/
theorem firstDN_pair_exponential_error (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) :
    |-deriv (firstEndSolution χ S a b) (-S) - a| +
      |deriv (firstEndSolution χ S a b) S - b| ≤
      ((84 + 32 * firstGrowingRatio 1) * (1 + S) * Real.exp (-2 * S)) * (|a| + |b|) := by
  have hsum : |firstEvenDN χ S - 1| + |firstOddDN S - 1| ≤
      (84 + 32 * firstGrowingRatio 1) * (1 + S) * Real.exp (-2 * S) := by
    have he := firstEvenDN_error χ hS
    have ho := firstOddDN_error (firstDNThreshold_one_le.trans hS)
    linarith only [he, ho]
  exact (firstDN_pair_error χ S a b).trans
    (mul_le_mul_of_nonneg_right hsum (add_nonneg (abs_nonneg a) (abs_nonneg b)))

/-- The allowed source coefficient decays rather than growing with the neck. -/
theorem firstEndCoefficient_bound (χ : ForceProfileCutoff) {S : ℝ}
    (hS : firstDNThreshold ≤ S) (a b : ℝ) :
    |firstEndCoefficient χ S a b| ≤ 16 * Real.pi * (|a| + |b|) * Real.exp (-S) := by
  have hw : 0 < firstCoreCauchy χ S :=
    lt_of_lt_of_le (div_pos (Real.exp_pos _) (by positivity)) (firstCoreCauchy_lower χ hS)
  have hnonneg : 0 ≤ 16 * Real.pi * (|a| + |b|) * Real.exp (-S) := by positivity
  have hcancel : Real.exp (-S) * Real.exp S = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold firstEndCoefficient
  rw [abs_div, abs_of_pos hw, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  apply (div_le_iff₀ hw).2
  calc
    |a + b| / 2 ≤ (|a| + |b|) / 2 := div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
    _ = (16 * Real.pi * (|a| + |b|) * Real.exp (-S)) * (Real.exp S / (32 * Real.pi)) := by
      calc
        _ = (|a| + |b|) * (Real.exp (-S) * Real.exp S) / 2 := by rw [hcancel]; ring
        _ = _ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (firstCoreCauchy_lower χ hS) hnonneg


end Steklov.Realization.Analytic.Neck
