module

public import SteklovLean.Realization.Analytic.ArticleOmega

@[expose] public section

/-! A fixed smooth logarithmic profile with bounds independent of geometry. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Set Filter

def articleOmegaLogProfile (s : ℝ) : ℝ := -Real.log (articleOmegaRadial (Real.exp s))

theorem contDiff_articleOmegaLogProfile : ContDiff ℝ ∞ articleOmegaLogProfile := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have hc := (contDiffAt_articleOmegaRadial (Real.exp_ne_zero s)).comp s Real.contDiff_exp.contDiffAt
  exact (hc.log (articleOmegaRadial_pos (Real.exp_pos s)).ne').neg


theorem articleOmegaLogProfile_end {s : ℝ} (hs : Real.log 3≤s) : articleOmegaLogProfile s=0 := by
  have he : 3≤Real.exp s := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<3)).mp hs
  unfold articleOmegaLogProfile
  rw [articleOmegaRadial_far he,Real.log_one,neg_zero]

theorem articleOmegaLogProfile_iteratedDeriv_end (n : ℕ) {s : ℝ} (hs : Real.log 3<s) :
    iteratedDeriv n articleOmegaLogProfile s=0 := by
  have he : articleOmegaLogProfile =ᶠ[nhds s] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact articleOmegaLogProfile_end ht.le
  rw [he.iteratedDeriv_eq n]
  exact iteratedDeriv_const_zero

theorem articleOmegaLogProfile_derivatives_bounded (n : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ s, 0≤s → |iteratedDeriv n articleOmegaLogProfile s|≤B := by
  have hc := contDiff_articleOmegaLogProfile.continuous_iteratedDeriv n (by simp)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn (iteratedDeriv n articleOmegaLogProfile) (Icc 0 (Real.log 3+1)))
  refine ⟨max 0 B,le_max_left _ _,fun s hs => ?_⟩
  by_cases h : s≤Real.log 3+1
  · exact (show |iteratedDeriv n articleOmegaLogProfile s|≤B by
      simpa only [Real.norm_eq_abs] using hB s ⟨hs,h⟩).trans (le_max_right _ _)
  · rw [articleOmegaLogProfile_iteratedDeriv_end n (by linarith),abs_zero]
    exact le_max_left _ _

def articleOmegaLogProfileBound (n : ℕ) : ℝ := (articleOmegaLogProfile_derivatives_bounded n).choose

theorem articleOmegaLogProfileBound_nonneg (n : ℕ) : 0≤articleOmegaLogProfileBound n :=
  (articleOmegaLogProfile_derivatives_bounded n).choose_spec.1

theorem abs_articleOmegaLogProfile_iteratedDeriv_le (n : ℕ) {s : ℝ} (hs : 0≤s) :
    |iteratedDeriv n articleOmegaLogProfile s|≤articleOmegaLogProfileBound n :=
  (articleOmegaLogProfile_derivatives_bounded n).choose_spec.2 s hs

end Steklov.Realization.Analytic
