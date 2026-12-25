module

public import SteklovLean.Realization.Analytic.HoleGlobalNativeStripLogRate
public import SteklovLean.Realization.Analytic.HoleNativePatchSmallness
public import SteklovLean.Realization.Analytic.HoleSourceTraceLogRatePolynomial

@[expose] public section

/-! For lem:lift: the gradient constant of the correction, `holeGlobalNativeStripLogRateConstant`, is bounded by
a fixed power of `1/|d|`, uniformly on the truncated sheet. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

/-- The rate constant is linear in the size of the data. -/
theorem holeGlobalCorrectionLogRateConstant_scale (α : ℝ≥0) (d t u : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    holeGlobalCorrectionLogRateConstant α d t u N = N * holeGlobalCorrectionLogRateConstant α d t u 1 := by
  have h1 : (holeGlobalCorrectionLogCoefficients α d t u N).1 =
      N * (holeGlobalCorrectionLogCoefficients α d t u 1).1 := by
    unfold holeGlobalCorrectionLogCoefficients; ring
  have h2 : (holeGlobalCorrectionLogCoefficients α d t u N).2.1 =
      N * (holeGlobalCorrectionLogCoefficients α d t u 1).2.1 := by
    unfold holeGlobalCorrectionLogCoefficients; ring
  have h3 : (holeGlobalCorrectionLogCoefficients α d t u N).2.2 =
      N * (holeGlobalCorrectionLogCoefficients α d t u 1).2.2 := by
    unfold holeGlobalCorrectionLogCoefficients; ring
  unfold holeGlobalCorrectionLogRateConstant
  dsimp only
  rw [h1, h2, h3, abs_mul, abs_mul, abs_mul, abs_of_nonneg hN]
  ring

/-- The logarithm at height `u` against the one at the source height. -/
theorem log_height_le {k e : ℝ} (hk : 0 < k) (he : 0 ≤ e) :
    Real.log (k * (e + Real.pi) + 2 * Real.pi * k + 2) ≤ Real.log (4 + 2 * Real.pi * k) + (1 + e) := by
  have hpi := Real.pi_gt_three
  have hkpi : 0 < Real.pi * k := by positivity
  have hle : k * (e + Real.pi) + 2 * Real.pi * k + 2 ≤ (4 + 2 * Real.pi * k) * (2 + e) := by
    nlinarith [mul_nonneg hk.le he, mul_nonneg hkpi.le he, mul_pos hk (by linarith : 0 < Real.pi - 3)]
  refine (Real.log_le_log (by positivity) hle).trans ?_
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + e)]

/-- Polynomial bound of the rate constant at height `u`. -/
theorem holeGlobalCorrectionLogRateConstant_le_pow {α : ℝ≥0} (hα : 0 < (α : ℝ)) {d L t u : ℝ} (hd0 : FilledPole d)
    (hd : d ≤ 1 / 2) (ht0 : filledDoublingA d ≤ t) (ht : t ≤ filledDoublingT d + L) :
    holeGlobalCorrectionLogRateConstant α d t u 1 ≤
      2 * holeResidualCorrectionRatePolynomialConstant α L * (1 + |u - t|) * (1 / |d|) ^ 10 := by
  have hres := holeResidualCorrectionLogRateConstant_le_inverse_neck_pow hα hd0 hd ht0 ht
  set A := Real.pi * holeResidualSharpCompactConstant α * 1 with hAdef
  set W := 4 * Real.pi * holeGlobalMetricResidualConstant α * 1 with hWdef
  set k := filledDoublingScale d t with hkdef
  set Q := 12 * Real.exp 8 / (2 * Real.pi) with hQdef
  set e := |u - t| with hedef
  have he : 0 ≤ e := abs_nonneg _
  have hk : 0 < k := filledDoublingScale_pos hd0.le hd ht0
  have hA : 0 ≤ A := by have := holeResidualSharpCompactConstant_nonneg hα; positivity
  have hW : 0 ≤ W := by have := holeGlobalMetricResidualConstant_nonneg hα; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm1 : 0 ≤ W / Real.log 2 := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hmass := filledGreenStripMassCoefficient_nonneg hd0 (by linarith : filledDoublingA d ≤ t + 8)
  have hpi := Real.pi_gt_three
  have hpk : 0 < Real.pi * k := by positivity
  have hlog1 : 0 ≤ Real.log (4 + 2 * Real.pi * k) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log (k * (e + Real.pi) + 2 * Real.pi * k + 2) := Real.log_nonneg (by
    have := mul_nonneg hk.le he; linarith)
  have hlog := log_height_le hk he
  set G := filledGreenStripMassCoefficient d (t + 8) + 6 + 6 * Real.log (4 + 2 * Real.pi * k) +
    2 * (|Real.log k| + Real.log 2) with hG
  set G' := filledGreenStripMassCoefficient d (t + 8) + 6 +
    6 * Real.log (k * (e + Real.pi) + 2 * Real.pi * k + 2) + 2 * (|Real.log k| + Real.log 2) with hG'
  have hG0 : 0 ≤ G := by have := abs_nonneg (Real.log k); positivity
  have hG0' : 0 ≤ G' := by have := abs_nonneg (Real.log k); positivity
  have hGG : G' ≤ G + 6 * (1 + e) := by rw [hG, hG']; linarith
  have hG6 : 6 ≤ G := by have := abs_nonneg (Real.log k); rw [hG]; linarith
  have e1 : holeGlobalCorrectionLogRateConstant α d t u 1 =
      Q * (18 * A + G' * (A + 2 * W)) + Q * (6 * A + G' * (W / Real.log 2) + 6 * (A + 2 * W)) +
        Q * 6 * (W / Real.log 2) := by
    change |Q * (18 * A + G' * (A + 2 * W))| + |Q * (6 * A + G' * (W / Real.log 2) + 6 * (A + 2 * W))| +
      |Q * 6 * (W / Real.log 2)| = _
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have e2 : holeResidualCorrectionLogRateConstant α d t 1 =
      Q * (18 * A + G * (A + 2 * W)) + Q * (6 * A + G * (W / Real.log 2) + 6 * (A + 2 * W)) +
        Q * 6 * (W / Real.log 2) := by
    change |Q * (18 * A + G * (A + 2 * W))| + |Q * (6 * A + G * (W / Real.log 2) + 6 * (A + 2 * W))| +
      |Q * 6 * (W / Real.log 2)| = _
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hs : 0 ≤ Q * (A + 2 * W + W / Real.log 2) := by positivity
  have hsG : Q * (A + 2 * W + W / Real.log 2) * 6 ≤ holeResidualCorrectionLogRateConstant α d t 1 := by
    have h1 := mul_le_mul_of_nonneg_left hG6 hs
    have h2 : 0 ≤ Q * (24 * A + 6 * (A + 2 * W) + 6 * (W / Real.log 2)) := by positivity
    rw [e2]
    linarith
  have hmain : holeGlobalCorrectionLogRateConstant α d t u 1 ≤
      holeResidualCorrectionLogRateConstant α d t 1 * (2 * (1 + e)) := by
    have h1 := mul_le_mul_of_nonneg_left hGG hs
    have h2 := mul_le_mul_of_nonneg_right hsG (by linarith : 0 ≤ 1 + e)
    have h3 := holeResidualCorrectionLogRateConstant_nonneg α d t 1
    have h4 := mul_nonneg h3 he
    have h5 : holeGlobalCorrectionLogRateConstant α d t u 1 =
        holeResidualCorrectionLogRateConstant α d t 1 +
          (Q * (A + 2 * W + W / Real.log 2) * G' - Q * (A + 2 * W + W / Real.log 2) * G) := by
      rw [e1, e2]; ring
    rw [h5]
    linarith
  refine hmain.trans ((mul_le_mul_of_nonneg_right hres (by linarith)).trans_eq ?_)
  ring

/-- Constant in the polynomial bound of the strip rate. -/
def stripRatePolynomialConstant (α : ℝ≥0) (δ L : ℝ) : ℝ :=
  50 * holeResidualCorrectionRatePolynomialConstant α L +
    520 * filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ L * holeResidualSharpCompactConstant α

/-- **Polynomial bound of the strip rate**: a fixed power of `1/|d|`, linear in the height and in the data. -/
theorem holeGlobalNativeStripLogRateConstant_le_pow {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ L d t b N : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (ht0 : filledDoublingA d ≤ t)
    (ht : t ≤ filledDoublingT d + L) (hN : 0 ≤ N) :
    holeGlobalNativeStripLogRateConstant α δ L d t b N ≤
      stripRatePolynomialConstant α δ L * (1 + (|filledDoublingA d - t| + |b + 1 - t|)) * (1 / |d|) ^ 41 * N := by
  set e := |filledDoublingA d - t| + |b + 1 - t| with he
  have he0 : 0 ≤ e := by positivity
  have hC := holeResidualCorrectionRatePolynomialConstant_nonneg hα L
  have hF := filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L
  have hS := holeResidualSharpCompactConstant_nonneg hα
  have hΩ := filledOmegaC2JetBound_nonneg
  have hX : 1 ≤ 1 / |d| := hd0.one_le_inv hd
  have hX10 : (1 / |d|) ^ 10 ≤ (1 / |d|) ^ 41 := pow_le_pow_right₀ hX (by norm_num)
  have h1 := holeGlobalCorrectionLogRateConstant_le_pow (u := t + e) hα hd0 hd ht0 ht
  rw [add_sub_cancel_left, abs_of_nonneg he0] at h1
  have h2 : 2 * holeResidualCorrectionRatePolynomialConstant α L * (1 + e) * (1 / |d|) ^ 10 ≤
      2 * holeResidualCorrectionRatePolynomialConstant α L * (1 + e) * (1 / |d|) ^ 41 :=
    mul_le_mul_of_nonneg_left hX10 (by positivity)
  have h3 : 0 ≤ filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ L *
      holeResidualSharpCompactConstant α * (1 / |d|) ^ 41 := by positivity
  have hsecond : |65 * (8 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41)) *
      holeResidualSharpCompactConstant α * N| = 520 * (filledOmegaC2JetBound *
        filledCorrectionPolynomialConstant α δ L * holeResidualSharpCompactConstant α * (1 / |d|) ^ 41 * N) := by
    rw [abs_of_nonneg (by positivity)]; ring
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hN
  have h5 := mul_nonneg (mul_nonneg h3 he0) hN
  unfold holeGlobalNativeStripLogRateConstant
  rw [holeGlobalCorrectionLogRateConstant_scale α d t _ hN, hsecond, ← he]
  unfold stripRatePolynomialConstant
  have h6 : (50 * holeResidualCorrectionRatePolynomialConstant α L + 520 * filledOmegaC2JetBound *
      filledCorrectionPolynomialConstant α δ L * holeResidualSharpCompactConstant α) * (1 + e) * (1 / |d|) ^ 41 * N =
      25 * (N * (2 * holeResidualCorrectionRatePolynomialConstant α L * (1 + e) * (1 / |d|) ^ 41)) +
      520 * (filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ L *
        holeResidualSharpCompactConstant α * (1 / |d|) ^ 41 * N) +
      520 * (filledOmegaC2JetBound * filledCorrectionPolynomialConstant α δ L *
        holeResidualSharpCompactConstant α * (1 / |d|) ^ 41 * e * N) := by ring
  rw [h6]
  linarith


end Steklov.Realization.Analytic
