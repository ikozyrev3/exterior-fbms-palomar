module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SteklovLean.Realization.Analytic.NeckFirstPotential

@[expose] public section

/-! # First-mode tail cancellation estimates
These scalar estimates are uniform on ℝ. A globally bounded, compatible source
has a weighted primitive decaying on both ends. Constructing the article's
bounded collar extension and core-source pairing is still separate work.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem firstField_le_exp (σ : ℝ) : firstField σ ≤ 2 * Real.exp σ := by
  rw [firstField, ← one_div]
  apply (div_le_iff₀ (Real.cosh_pos σ)).2
  rw [Real.cosh_eq]
  have he := Real.exp_add σ (-σ)
  simp only [add_neg_cancel, Real.exp_zero] at he
  nlinarith [sq_nonneg (Real.exp σ)]

theorem firstField_le_exp_neg (σ : ℝ) : firstField σ ≤ 2 * Real.exp (-σ) := by
  rw [firstField, ← one_div]
  apply (div_le_iff₀ (Real.cosh_pos σ)).2
  rw [Real.cosh_eq]
  have he := Real.exp_add σ (-σ)
  simp only [add_neg_cancel, Real.exp_zero] at he
  nlinarith [sq_nonneg (Real.exp (-σ))]

theorem abs_firstLeftTail_le {q : ℝ → ℝ} {Q : ℝ} (_hQ : 0 ≤ Q)
    (hq : ∀ t, |q t| ≤ Q) (σ : ℝ) :
    |firstLeftTail q σ| ≤ 2 * Q * Real.exp σ := by
  have hi := (integrableOn_exp_Iic σ).const_mul (2 * Q)
  have hb : ∀ t : ℝ, ‖firstField t * q t‖ ≤ (2 * Q) * Real.exp t := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (firstField_pos t)]
    have h := mul_le_mul (firstField_le_exp t) (hq t) (abs_nonneg _) (by positivity)
    nlinarith
  have h := MeasureTheory.norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hb)
  simpa only [firstLeftTail, Real.norm_eq_abs, MeasureTheory.integral_const_mul,
    integral_exp_Iic] using h

theorem abs_firstRightTail_le {q : ℝ → ℝ} {Q : ℝ} (_hQ : 0 ≤ Q)
    (hq : ∀ t, |q t| ≤ Q) (σ : ℝ) :
    |firstRightTail q σ| ≤ 2 * Q * Real.exp (-σ) := by
  have hi := (integrableOn_exp_neg_Ioi σ).const_mul (2 * Q)
  have hb : ∀ t : ℝ, ‖firstField t * q t‖ ≤ (2 * Q) * Real.exp (-t) := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (firstField_pos t)]
    have h := mul_le_mul (firstField_le_exp_neg t) (hq t) (abs_nonneg _) (by positivity)
    nlinarith
  have h := MeasureTheory.norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hb)
  simpa only [firstRightTail, Real.norm_eq_abs, MeasureTheory.integral_const_mul,
    integral_exp_neg_Ioi] using h

/-- The two-tail argument in the proof of lem:neckpart, with an explicit constant. -/
theorem abs_firstPrimitive_le_exp_abs {q : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ t, |q t| ≤ Q)
    (hi : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hzero : firstPairing q = 0) (σ : ℝ) :
    |firstPrimitive q σ| ≤ 2 * Q * Real.exp (-|σ|) := by
  rcases le_total 0 σ with hpos | hneg
  · rw [firstPrimitive_eq_neg_rightTail hi hzero, abs_neg, abs_of_nonneg hpos]
    exact abs_firstRightTail_le hQ hq σ
  · rw [firstPrimitive_eq_leftTail hi, abs_of_nonpos hneg, neg_neg]
    exact abs_firstLeftTail_le hQ hq σ

theorem cosh_mul_exp_neg_abs_le (t : ℝ) :
    Real.cosh t * Real.exp (-|t|) ≤ 1 := by
  have hc : Real.cosh t ≤ Real.exp |t| := by
    have h := Real.cosh_add_sinh |t|
    rw [Real.cosh_abs] at h
    linarith [Real.sinh_nonneg_iff.mpr (abs_nonneg t)]
  have h := mul_le_mul_of_nonneg_right hc (Real.exp_pos (-|t|)).le
  simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using h

/-- No exponential loss in the height: a linear bound suffices for the
quadratic target estimate of the article. -/
theorem abs_firstPotential_le {q : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ t, |q t| ≤ Q)
    (hi : MeasureTheory.Integrable (fun t => firstField t * q t))
    (hzero : firstPairing q = 0) (σ : ℝ) :
    |firstPotential q σ| ≤ 2 * Q * |σ| := by
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) σ,
      ‖Real.cosh t ^ 2 * firstPrimitive q t‖ ≤ 2 * Q * Real.cosh σ := by
    intro t ht
    have hdist : |t| ≤ |σ| := by
      rcases le_total 0 σ with hpos | hneg
      · rw [Set.uIoc_of_le hpos] at ht
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg hpos]
        exact ht.2
      · rw [Set.uIoc_of_ge hneg] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hneg]
        linarith [ht.1]
    have hp := abs_firstPrimitive_le_exp_abs hQ hq hi hzero t
    have hc := cosh_mul_exp_neg_abs_le t
    have hcosh := Real.cosh_le_cosh.mpr hdist
    have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg (Real.cosh t))
    have hm2 := mul_le_mul_of_nonneg_left hc (Real.cosh_pos t).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 2 * Q by positivity),
      mul_le_mul_of_nonneg_left hcosh (show 0 ≤ 2 * Q by positivity)]
  have hb' : |firstOuterPrimitive q σ| ≤ 2 * Q * Real.cosh σ * |σ| := by
    simpa only [firstOuterPrimitive, Real.norm_eq_abs, sub_zero] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hm := mul_le_mul_of_nonneg_left hb' (firstField_pos σ).le
  have hcancel : firstField σ * Real.cosh σ = 1 := by
    exact inv_mul_cancel₀ (Real.cosh_pos σ).ne'
  rw [firstPotential, abs_mul, abs_of_pos (firstField_pos σ)]
  nlinarith [congrArg (fun x : ℝ => x * (2 * Q * |σ|)) hcancel]

end Steklov.Realization.Analytic.Neck
