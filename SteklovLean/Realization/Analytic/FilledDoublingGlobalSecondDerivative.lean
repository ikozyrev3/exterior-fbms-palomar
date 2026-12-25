module

public import SteklovLean.Realization.Analytic.FilledDoublingGlobalDriftBound

@[expose] public section

/-! Actual second chain derivative and parameter-uniform control. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Neck

theorem filledDoublingGlobalLogWeight_deriv_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (deriv (filledDoublingGlobalLogWeight d))
      (deriv (deriv articleOmegaLogProfile) (filledDoublingLogRadius d t)*
        (filledDoublingLogRadiusFirst d t)^2+
      deriv articleOmegaLogProfile (filledDoublingLogRadius d t)*filledDoublingLogRadiusSecond d t) t := by
  have hf : HasDerivAt (deriv articleOmegaLogProfile)
      (deriv (deriv articleOmegaLogProfile) (filledDoublingLogRadius d t)) (filledDoublingLogRadius d t) :=
    ((contDiff_infty_iff_deriv.mp contDiff_articleOmegaLogProfile).2.differentiable (by simp)).differentiableAt.hasDerivAt
  have hc := hf.comp t (filledDoublingLogRadius_hasDerivAt hd0 hd t)
  have hp := hc.mul (filledDoublingLogRadiusFirst_hasDerivAt hd0 hd t)
  have he : deriv (filledDoublingGlobalLogWeight d)=
      (fun s => deriv articleOmegaLogProfile (filledDoublingLogRadius d s)*filledDoublingLogRadiusFirst d s) :=
    funext (fun s => (filledDoublingGlobalLogWeight_hasDerivAt_profile hd0 hd s).deriv)
  rw [he]
  change HasDerivAt (fun s => deriv articleOmegaLogProfile (filledDoublingLogRadius d s)*
    filledDoublingLogRadiusFirst d s)
    (deriv (deriv articleOmegaLogProfile) (filledDoublingLogRadius d t)*
      filledDoublingLogRadiusFirst d t*filledDoublingLogRadiusFirst d t+
      deriv articleOmegaLogProfile (filledDoublingLogRadius d t)*filledDoublingLogRadiusSecond d t) t at hp
  exact hp.congr_deriv (by ring)

theorem abs_second_deriv_filledDoublingGlobalLogWeight_le {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) :
    |deriv (deriv (filledDoublingGlobalLogWeight d)) t|≤
      articleOmegaLogProfileBound 2+2*articleOmegaLogProfileBound 1 := by
  have hs := filledDoublingLogRadius_nonneg_on_end hd0 hd ht
  have h1 : |deriv articleOmegaLogProfile (filledDoublingLogRadius d t)|≤articleOmegaLogProfileBound 1 := by
    simpa only [iteratedDeriv_one] using abs_articleOmegaLogProfile_iteratedDeriv_le 1 hs
  have h2 : |deriv (deriv articleOmegaLogProfile) (filledDoublingLogRadius d t)|≤articleOmegaLogProfileBound 2 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using abs_articleOmegaLogProfile_iteratedDeriv_le 2 hs
  have ha := abs_filledDoublingLogRadiusFirst_le hd0 hd t
  have hb := abs_filledDoublingLogRadiusSecond_le hd0 hd t
  have hasq : |(filledDoublingLogRadiusFirst d t)^2|≤1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg (filledDoublingLogRadiusFirst d t)]
  have hm1 := mul_le_mul h2 hasq (abs_nonneg ((filledDoublingLogRadiusFirst d t)^2))
    (articleOmegaLogProfileBound_nonneg 2)
  have hm2 := mul_le_mul h1 hb (abs_nonneg (filledDoublingLogRadiusSecond d t))
    (articleOmegaLogProfileBound_nonneg 1)
  rw [(filledDoublingGlobalLogWeight_deriv_hasDerivAt hd0 hd t).deriv]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul]
    nlinarith [hm1,hm2])

theorem filledDoublingGlobalDrift_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (t : ℝ) :
    HasDerivAt (filledDoublingGlobalDrift d)
      (2*deriv (deriv (filledDoublingGlobalLogWeight d)) t) t := by
  have h := (filledDoublingGlobalLogWeight_deriv_hasDerivAt hd0 hd t).const_mul 2
  rw [← (filledDoublingGlobalLogWeight_deriv_hasDerivAt hd0 hd t).deriv] at h
  exact h

theorem abs_deriv_filledDoublingGlobalDrift_le {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) :
    |deriv (filledDoublingGlobalDrift d) t|≤2*(articleOmegaLogProfileBound 2+2*articleOmegaLogProfileBound 1) := by
  rw [(filledDoublingGlobalDrift_hasDerivAt hd0 hd t).deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (abs_second_deriv_filledDoublingGlobalLogWeight_le hd0 hd ht) (by norm_num)

end Steklov.Realization.Analytic
