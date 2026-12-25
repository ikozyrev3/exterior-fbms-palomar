module

public import SteklovLean.Realization.Analytic.FilledDoublingArticleOmega

@[expose] public section

/-! Actual radial logarithmic profile of the global article weight. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Neck

theorem filledDoublingNativeImmersion_norm_angle_independent {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t θ φ : ℝ) :
    ‖(filledDoublingNativeImmersion hd0 hd).toFun (t,θ)‖=
      ‖(filledDoublingNativeImmersion hd0 hd).toFun (t,φ)‖ := by
  have h1 := filledDoublingNativeImmersion_norm_sq hd0 hd t θ
  have h2 := filledDoublingNativeImmersion_norm_sq hd0 hd t φ
  nlinarith only [h1,h2,norm_nonneg ((filledDoublingNativeImmersion hd0 hd).toFun (t,θ)),
    norm_nonneg ((filledDoublingNativeImmersion hd0 hd).toFun (t,φ))]

theorem filledDoublingArticleOmega_angle_independent {d : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t θ φ : ℝ) :
    filledDoublingArticleOmega d (t,θ)=filledDoublingArticleOmega d (t,φ) := by
  rw [filledDoublingArticleOmega_native hd0 hd,filledDoublingArticleOmega_native hd0 hd]
  unfold articleOmega
  rw [filledDoublingNativeImmersion_norm_angle_independent hd0 hd t θ φ]

def filledDoublingGlobalLogWeight (d t : ℝ) : ℝ :=
  -Real.log (filledDoublingArticleOmega d (t,0))

theorem contDiff_filledDoublingGlobalLogWeight {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    ContDiff ℝ ∞ (filledDoublingGlobalLogWeight d) := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => filledDoublingArticleOmega d (t,0)) :=
    (contDiff_filledDoublingArticleOmega hd0 hd).comp (contDiff_id.prodMk contDiff_const)
  exact (hc.log (fun t => (filledDoublingArticleOmega_pos hd0 hd (t,0)).ne')).neg

theorem filledDoublingArticleOmega_eq_exp_globalLogWeight {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (p : ℝ × ℝ) :
    filledDoublingArticleOmega d p=Real.exp (-filledDoublingGlobalLogWeight d p.1) := by
  rw [filledDoublingArticleOmega_angle_independent hd0 hd p.1 p.2 0]
  simp only [filledDoublingGlobalLogWeight,neg_neg]
  exact (Real.exp_log (filledDoublingArticleOmega_pos hd0 hd (p.1,0))).symm


end Steklov.Realization.Analytic
