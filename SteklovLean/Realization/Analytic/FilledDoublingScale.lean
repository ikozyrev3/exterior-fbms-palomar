module

public import SteklovLean.Realization.Analytic.FilledDoublingParameters

@[expose] public section

/-! Explicit scale bounds on t<=T+L for the exact doubling path.
These are scalar identities/estimates for the article's lambda; geometric
coordinate norm conversion is a separate obligation. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledDoublingScale (d t : ℝ) : ℝ :=
  filledDoublingC d*Real.sqrt (1-(filledDoublingC d)^2)*Real.cosh t

theorem filledDoubling_sech_eq {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    Real.sqrt (1-(filledDoublingC d)^2)=(Real.cosh (filledDoublingA d))⁻¹ := by
  have h := neckPotential_eq_sech_sq (filledDoublingA d)
  have hw := zeroField_filledDoublingA hd0 hd
  change 1-zeroField (filledDoublingA d)^2=(Real.cosh (filledDoublingA d))⁻¹^2 at h
  rw [hw] at h
  rw [h,Real.sqrt_sq (by positivity)]

theorem filledDoublingScale_lower {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) : filledDoublingC d≤filledDoublingScale d t := by
  have ha := filledDoublingA_nonneg hd
  have hmono : Real.cosh (filledDoublingA d)≤Real.cosh t := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg ha,abs_of_nonneg (ha.trans ht)]; exact ht)
  have hcoef : 0≤filledDoublingC d*Real.sqrt (1-(filledDoublingC d)^2) :=
    mul_nonneg (filledDoublingC_pos hd).le (Real.sqrt_nonneg _)
  calc
    filledDoublingC d=filledDoublingC d*Real.sqrt (1-(filledDoublingC d)^2)*Real.cosh (filledDoublingA d) := by
      rw [filledDoubling_sech_eq hd0 hd,mul_assoc,inv_mul_cancel₀ (Real.cosh_pos _).ne',mul_one]
    _ ≤filledDoublingScale d t := mul_le_mul_of_nonneg_left hmono hcoef

theorem filledDoublingScale_le_exp {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) : filledDoublingScale d t≤Real.exp t := by
  have hc0 := (filledDoublingC_pos hd).le
  have hc1 : filledDoublingC d≤1 := (filledDoublingC_upper hd0).trans (by norm_num)
  have hη : Real.sqrt (1-(filledDoublingC d)^2)≤1 := by
    have h := Real.sqrt_le_sqrt (show 1-(filledDoublingC d)^2≤1 by nlinarith [sq_nonneg (filledDoublingC d)])
    simpa only [Real.sqrt_one] using h
  have hcoef : filledDoublingC d*Real.sqrt (1-(filledDoublingC d)^2)≤1 :=
    (mul_le_mul hc1 hη (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ)≤1)).trans_eq (by ring)
  have ht0 := (filledDoublingA_nonneg hd).trans ht
  have hcosh : Real.cosh t≤Real.exp t := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (show -t≤t by linarith)
    linarith
  exact (mul_le_of_le_one_left (Real.cosh_pos t).le hcoef).trans hcosh

theorem filledDoubling_exp_T {d : ℝ} (hd0 : FilledPole d) :
    Real.exp (filledDoublingT d)=Real.exp (filledDoublingA d)*(1/|d|)^10 := by
  unfold filledDoublingT
  rw [Real.exp_add]
  have h : Real.exp (10*Real.log (1/d))=(1/|d|)^10 := by
    rw [← log_one_div_abs,show (10 : ℝ)*Real.log (1/|d|)=(10 : ℕ)*Real.log (1/|d|) by norm_num,
      Real.exp_nat_mul,Real.exp_log (one_div_pos.mpr hd0.abs_pos)]
  rw [h]

theorem filledDoubling_exp_truncated_bound {d t L : ℝ} (hd0 : FilledPole d) (hd : d≤1/2)
    (ht : t≤filledDoublingT d+L) : Real.exp t≤(3*Real.exp L)*(1/|d|)^10 := by
  have h := Real.exp_le_exp.mpr ht
  rw [Real.exp_add,filledDoubling_exp_T hd0] at h
  have ha := exp_filledDoublingA_le_three hd0.le hd
  have hm := mul_le_mul_of_nonneg_right ha (mul_nonneg (by positivity : 0≤(1/|d|)^10) (Real.exp_pos L).le)
  exact h.trans (by nlinarith only [hm])

theorem filledDoublingScale_truncated_bound {d t L : ℝ} (hd0 : FilledPole d) (hd : d≤1/2)
    (ht0 : filledDoublingA d≤t) (ht : t≤filledDoublingT d+L) :
    filledDoublingC d≤filledDoublingScale d t ∧
      filledDoublingScale d t≤(3*Real.exp L)*(1/|d|)^10 :=
  ⟨filledDoublingScale_lower hd0.le hd ht0,
    (filledDoublingScale_le_exp hd0.le hd ht0).trans (filledDoubling_exp_truncated_bound hd0 hd ht)⟩

theorem filledDoublingScale_inverse_bound {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) : (filledDoublingScale d t)⁻¹≤2 := by
  have hl := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0 hd ht)
  have hp : 0<filledDoublingScale d t := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1/2) hl
  rw [← one_div]
  exact (div_le_iff₀ hp).mpr (by linarith)

end Steklov.Realization.Analytic
