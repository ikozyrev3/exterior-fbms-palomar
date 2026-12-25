module

public import SteklovLean.Realization.Analytic.FilledDoublingScale
public import SteklovLean.Realization.Analytic.NeckCatenoidScaleComparison

@[expose] public section

/-! Literal article annulus, its actual derivatives and induced metric.
The metric is computed from the translated homothetic immersion, not
supplied as an assumption. Source: pinned lines 338-364, 1521-1534. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck
open SteklovLean.CatenoidHarmonicEndData (dot3 catTangentσ catTangentθ)

def filledDoublingWaist (d : ℝ) : ℝ :=
  filledDoublingC d*Real.sqrt (1-(filledDoublingC d)^2)

def filledDoublingAnnulus (d t θ : ℝ) : ℝ × ℝ × ℝ :=
  (filledDoublingScale d t*Real.cos θ,filledDoublingScale d t*Real.sin θ,
    Real.sqrt (1-(filledDoublingC d)^2)+filledDoublingWaist d*(t-filledDoublingA d))

theorem filledDoublingWaist_pos {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) : 0<filledDoublingWaist d := by
  unfold filledDoublingWaist
  rw [filledDoubling_sech_eq hd0 hd]
  exact mul_pos (filledDoublingC_pos hd) (inv_pos.mpr (Real.cosh_pos _))

theorem filledDoublingAnnulus_eq_scaled_translation (d t θ : ℝ) :
    filledDoublingAnnulus d t θ=scaledCatenoidImmersion (filledDoublingWaist d) t θ-
      (0,0,filledDoublingWaist d*filledDoublingA d-Real.sqrt (1-(filledDoublingC d)^2)) := by
  ext <;> simp [filledDoublingAnnulus,filledDoublingScale,filledDoublingWaist,
    scaledCatenoidImmersion,SteklovLean.CatenoidHarmonicEndData.catImmersion] <;> ring


theorem filledDoubling_metric_eq_scale (d t : ℝ) :
    scaledCatenoidMetricCoefficient (filledDoublingWaist d) t=(filledDoublingScale d t)^2 := by
  rw [scaledCatenoidMetricCoefficient_eq]
  rfl


theorem filledDoubling_metric_patch_comparison {d s t L : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hpatch : |s-t|≤L) :
    (filledDoublingScale d s)^2≤Real.exp (2*L)*(filledDoublingScale d t)^2 ∧
      (filledDoublingScale d t)^2≤Real.exp (2*L)*(filledDoublingScale d s)^2 := by
  have h1 := scaledCatenoidMetricCoefficient_patch_comparison (filledDoublingWaist_pos hd0 hd) hpatch
  have h2 := scaledCatenoidMetricCoefficient_patch_comparison (filledDoublingWaist_pos hd0 hd)
    (show |t-s|≤L by simpa only [abs_sub_comm] using hpatch)
  exact ⟨by simpa only [filledDoubling_metric_eq_scale] using h1,
    by simpa only [filledDoubling_metric_eq_scale] using h2⟩

theorem filledDoublingScale_pos {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) : 0<filledDoublingScale d t :=
  (filledDoublingC_pos hd).trans_le (filledDoublingScale_lower hd0 hd ht)


theorem filledDoublingScale_boundary {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    filledDoublingScale d (filledDoublingA d)=filledDoublingC d := by
  unfold filledDoublingScale
  rw [filledDoubling_sech_eq hd0 hd,mul_assoc,inv_mul_cancel₀ (Real.cosh_pos _).ne',mul_one]


end Steklov.Realization.Analytic
