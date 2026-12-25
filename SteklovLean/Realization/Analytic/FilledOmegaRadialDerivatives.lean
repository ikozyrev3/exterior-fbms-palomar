module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalThirdDerivative

@[expose] public section

/-! Actual first three derivatives of the article Omega multiplier,
with constants independent of the positive geometric parameter. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledOmegaRadial (d t : ℝ) : ℝ := Real.exp (-filledDoublingGlobalLogWeight d t)
def filledOmegaRadialFirst (d t : ℝ) : ℝ :=
  -deriv (filledDoublingGlobalLogWeight d) t*filledOmegaRadial d t
def filledOmegaRadialSecond (d t : ℝ) : ℝ :=
  ((deriv (filledDoublingGlobalLogWeight d) t)^2-
    deriv (deriv (filledDoublingGlobalLogWeight d)) t)*filledOmegaRadial d t
def filledOmegaRadialThird (d t : ℝ) : ℝ :=
  (-(deriv (filledDoublingGlobalLogWeight d) t)^3+
    3*deriv (filledDoublingGlobalLogWeight d) t*deriv (deriv (filledDoublingGlobalLogWeight d)) t-
    deriv (deriv (deriv (filledDoublingGlobalLogWeight d))) t)*filledOmegaRadial d t

theorem filledOmegaRadial_eq_articleOmega {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t θ : ℝ) :
    filledOmegaRadial d t=filledDoublingArticleOmega d (t,θ) :=
  (filledDoublingArticleOmega_eq_exp_globalLogWeight hd0 hd (t,θ)).symm

theorem filledOmegaRadial_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (filledOmegaRadial d) (filledOmegaRadialFirst d t) t := by
  have h := (((contDiff_filledDoublingGlobalLogWeight hd0 hd).differentiable (by simp)).differentiableAt.hasDerivAt (x := t)).neg.exp
  change HasDerivAt (filledOmegaRadial d) _ t at h
  exact h.congr_deriv (by simp only [filledOmegaRadial,filledOmegaRadialFirst,Pi.neg_apply]; ring)

theorem filledOmegaRadialFirst_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (filledOmegaRadialFirst d) (filledOmegaRadialSecond d t) t := by
  have h := filledDoublingGlobalLogWeight_deriv_hasDerivAt hd0 hd t
  have hd1 : HasDerivAt (deriv (filledDoublingGlobalLogWeight d))
      (deriv (deriv (filledDoublingGlobalLogWeight d)) t) t := by rw [h.deriv]; exact h
  have he := hd1.neg.mul (filledOmegaRadial_hasDerivAt hd0 hd t)
  change HasDerivAt (filledOmegaRadialFirst d) _ t at he
  exact he.congr_deriv (by simp only [filledOmegaRadialFirst,filledOmegaRadialSecond,Pi.neg_apply]; ring)

theorem filledOmegaRadialSecond_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (filledOmegaRadialSecond d) (filledOmegaRadialThird d t) t := by
  have h1 := filledDoublingGlobalLogWeight_deriv_hasDerivAt hd0 hd t
  have h2 := filledDoublingGlobalLogWeight_second_hasDerivAt hd0 hd t
  have hd1 : HasDerivAt (deriv (filledDoublingGlobalLogWeight d))
      (deriv (deriv (filledDoublingGlobalLogWeight d)) t) t := by rw [h1.deriv]; exact h1
  have hd2 : HasDerivAt (deriv (deriv (filledDoublingGlobalLogWeight d)))
      (deriv (deriv (deriv (filledDoublingGlobalLogWeight d))) t) t := by rw [h2.deriv]; exact h2
  have he := ((hd1.pow 2).sub hd2).mul (filledOmegaRadial_hasDerivAt hd0 hd t)
  change HasDerivAt (filledOmegaRadialSecond d) _ t at he
  exact he.congr_deriv (by simp only [filledOmegaRadialFirst,filledOmegaRadialSecond,filledOmegaRadialThird,
    Pi.sub_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]; ring)

def filledOmegaDerivativeBound1 : ℝ := articleOmegaLogProfileBound 1
def filledOmegaDerivativeBound2 : ℝ := articleOmegaLogProfileBound 2+2*articleOmegaLogProfileBound 1
def filledOmegaDerivativeBound3 : ℝ :=
  articleOmegaLogProfileBound 3+6*articleOmegaLogProfileBound 2+24*articleOmegaLogProfileBound 1

theorem filledOmegaRadial_uniform_derivative_bounds {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) :
    |filledOmegaRadial d t|≤1 ∧
    |filledOmegaRadialFirst d t|≤filledOmegaDerivativeBound1 ∧
    |filledOmegaRadialSecond d t|≤filledOmegaDerivativeBound1^2+filledOmegaDerivativeBound2 ∧
    |filledOmegaRadialThird d t|≤filledOmegaDerivativeBound1^3+
      3*filledOmegaDerivativeBound1*filledOmegaDerivativeBound2+filledOmegaDerivativeBound3 := by
  have h0 : |filledOmegaRadial d t|≤1 := by
    rw [filledOmegaRadial_eq_articleOmega hd0 hd t 0,abs_of_pos (filledDoublingArticleOmega_pos hd0 hd (t,0))]
    exact (filledDoublingArticleOmega_uniform_bounds hd0 hd (t,0) ht).2
  have h1 := abs_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht
  have h2 := abs_second_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht
  have h3 := abs_third_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht
  change |deriv (filledDoublingGlobalLogWeight d) t|≤filledOmegaDerivativeBound1 at h1
  change |deriv (deriv (filledDoublingGlobalLogWeight d)) t|≤filledOmegaDerivativeBound2 at h2
  change |deriv (deriv (deriv (filledDoublingGlobalLogWeight d))) t|≤filledOmegaDerivativeBound3 at h3
  have hB1 : 0≤filledOmegaDerivativeBound1 := articleOmegaLogProfileBound_nonneg 1
  have hB2 : 0≤filledOmegaDerivativeBound2 := by
    unfold filledOmegaDerivativeBound2
    positivity [articleOmegaLogProfileBound_nonneg 2,articleOmegaLogProfileBound_nonneg 1]
  have hB3 : 0≤filledOmegaDerivativeBound3 := by
    unfold filledOmegaDerivativeBound3
    positivity [articleOmegaLogProfileBound_nonneg 3,articleOmegaLogProfileBound_nonneg 2,articleOmegaLogProfileBound_nonneg 1]
  refine ⟨h0,?_,?_,?_⟩
  · rw [filledOmegaRadialFirst,abs_mul,abs_neg]
    exact (mul_le_mul h1 h0 (abs_nonneg _) hB1).trans_eq (mul_one _)
  · have hp : |(deriv (filledDoublingGlobalLogWeight d) t)^2-
        deriv (deriv (filledDoublingGlobalLogWeight d)) t|≤filledOmegaDerivativeBound1^2+filledOmegaDerivativeBound2 := by
      apply (abs_sub _ _).trans
      rw [abs_pow]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 2) h2
    rw [filledOmegaRadialSecond,abs_mul]
    exact (mul_le_mul hp h0 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  · have hp : |-(deriv (filledDoublingGlobalLogWeight d) t)^3+
        3*deriv (filledDoublingGlobalLogWeight d) t*deriv (deriv (filledDoublingGlobalLogWeight d)) t-
        deriv (deriv (deriv (filledDoublingGlobalLogWeight d))) t|≤
        filledOmegaDerivativeBound1^3+3*filledOmegaDerivativeBound1*filledOmegaDerivativeBound2+filledOmegaDerivativeBound3 := by
      apply (abs_sub _ _).trans
      apply add_le_add _ h3
      apply (abs_add_le _ _).trans
      rw [abs_neg,abs_pow,abs_mul,abs_mul]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ)≤3)]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 3)
        (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (abs_nonneg _) (by positivity))
    rw [filledOmegaRadialThird,abs_mul]
    exact (mul_le_mul hp h0 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

end Steklov.Realization.Analytic
