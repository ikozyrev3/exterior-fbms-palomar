module

public import SteklovLean.Realization.Analytic.ArticleOmegaLogProfile
public import SteklovLean.Realization.Analytic.FilledDoublingCollarCoefficientBounds
public import SteklovLean.Realization.Analytic.FilledDoublingGlobalJacobiFormula

@[expose] public section

/-! A fixed profile supplies a genuinely parameter-uniform global drift bound. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Neck

theorem filledDoublingGlobalLogWeight_eq_profile {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    filledDoublingGlobalLogWeight d t=articleOmegaLogProfile (filledDoublingLogRadius d t) := by
  have hn := norm_pos_iff.mpr (filledDoublingNativeImmersion_ne_zero hd0 hd (t,0))
  unfold filledDoublingGlobalLogWeight articleOmegaLogProfile
  rw [filledDoublingArticleOmega_native hd0 hd,filledDoublingLogRadius_eq_native hd0 hd t 0,
    Real.exp_log hn]
  rfl

theorem filledDoublingLogRadius_nonneg_on_end {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) : 0≤filledDoublingLogRadius d t := by
  rw [filledDoublingLogRadius_eq_native hd0 hd t 0]
  exact Real.log_nonneg (filledDoublingNativeImmersion_norm_ge_one hd0 hd ht 0)

theorem filledDoublingGlobalLogWeight_hasDerivAt_profile {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (filledDoublingGlobalLogWeight d)
      (deriv articleOmegaLogProfile (filledDoublingLogRadius d t)*filledDoublingLogRadiusFirst d t) t := by
  have hf : HasDerivAt articleOmegaLogProfile (deriv articleOmegaLogProfile (filledDoublingLogRadius d t))
      (filledDoublingLogRadius d t) :=
    (contDiff_articleOmegaLogProfile.differentiable (by simp)).differentiableAt.hasDerivAt
  have h := hf.comp t (filledDoublingLogRadius_hasDerivAt hd0 hd t)
  have he : (fun s => articleOmegaLogProfile (filledDoublingLogRadius d s))=
      filledDoublingGlobalLogWeight d := funext (fun s => (filledDoublingGlobalLogWeight_eq_profile hd0 hd s).symm)
  change HasDerivAt (fun s => articleOmegaLogProfile (filledDoublingLogRadius d s)) _ t at h
  rw [he] at h
  exact h

theorem abs_deriv_filledDoublingGlobalLogWeight_le {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) :
    |deriv (filledDoublingGlobalLogWeight d) t|≤articleOmegaLogProfileBound 1 := by
  have hf : |deriv articleOmegaLogProfile (filledDoublingLogRadius d t)|≤articleOmegaLogProfileBound 1 := by
    simpa only [iteratedDeriv_one] using
      (abs_articleOmegaLogProfile_iteratedDeriv_le 1 (filledDoublingLogRadius_nonneg_on_end hd0 hd ht))
  rw [(filledDoublingGlobalLogWeight_hasDerivAt_profile hd0 hd t).deriv,abs_mul]
  exact (mul_le_mul hf (abs_filledDoublingLogRadiusFirst_le hd0 hd t) (abs_nonneg _)
    (articleOmegaLogProfileBound_nonneg 1)).trans (by simp)

theorem abs_filledDoublingGlobalDrift_le {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) :
    |filledDoublingGlobalDrift d t|≤2*articleOmegaLogProfileBound 1 := by
  unfold filledDoublingGlobalDrift
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (abs_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht) (by norm_num)

end Steklov.Realization.Analytic
