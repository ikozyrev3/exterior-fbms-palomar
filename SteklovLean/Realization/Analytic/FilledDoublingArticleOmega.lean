module

public import SteklovLean.Realization.Analytic.ArticleOmega
public import SteklovLean.Realization.Analytic.FilledDoublingCollarBoundary
public import SteklovLean.Realization.Analytic.FilledDoublingExteriorRadius

@[expose] public section

/-! Genuine global article weight restricted to the translated filled annulus. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Neck Set

def filledDoublingArticleOmega (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  articleOmega (neckEuclideanCoordinates (filledDoublingAnnulus d p.1 p.2))

theorem filledDoublingArticleOmega_native {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (p : ℝ × ℝ) :
    filledDoublingArticleOmega d p=articleOmega ((filledDoublingNativeImmersion hd0 hd).toFun p) := by
  rw [filledDoublingNativeImmersion_toFun]
  rfl

theorem filledDoublingNativeImmersion_ne_zero {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (p : ℝ × ℝ) :
    (filledDoublingNativeImmersion hd0 hd).toFun p≠0 := by
  have hp := filledDoublingRadiusSq_pos hd0 hd p.1
  have he := filledDoublingNativeImmersion_norm_sq hd0 hd p.1 p.2
  intro hz
  change ‖(filledDoublingNativeImmersion hd0 hd).toFun p‖^2=filledDoublingRadiusSq d p.1 at he
  rw [hz,norm_zero,zero_pow (by norm_num)] at he
  linarith

theorem filledDoublingArticleOmega_collar {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (p : ℝ × ℝ)
    (hp : ‖(filledDoublingNativeImmersion hd0 hd).toFun p‖≤2) :
    filledDoublingArticleOmega d p=Real.exp (-filledDoublingLogRadius d p.1) := by
  rw [filledDoublingArticleOmega_native hd0 hd,articleOmega_collar (filledDoublingNativeImmersion_ne_zero hd0 hd p) hp,
    filledDoublingCollarFactor_eq_native hd0 hd p.1 p.2]

theorem filledDoublingArticleOmega_end {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (p : ℝ × ℝ)
    (hp : 3≤‖(filledDoublingNativeImmersion hd0 hd).toFun p‖) : filledDoublingArticleOmega d p=1 := by
  rw [filledDoublingArticleOmega_native hd0 hd,articleOmega_far hp]

theorem filledDoublingArticleOmega_pos {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (p : ℝ × ℝ) :
    0<filledDoublingArticleOmega d p := by
  rw [filledDoublingArticleOmega_native hd0 hd]
  exact articleOmega_pos (filledDoublingNativeImmersion_ne_zero hd0 hd p)

theorem filledDoublingArticleOmega_uniform_bounds {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (p : ℝ × ℝ) (hp : filledDoublingA d≤p.1) :
    1/3≤filledDoublingArticleOmega d p ∧ filledDoublingArticleOmega d p≤1 := by
  rw [filledDoublingArticleOmega_native hd0 hd]
  exact articleOmega_uniform_bounds (filledDoublingNativeImmersion_norm_ge_one hd0 hd hp p.2)

theorem contDiff_filledDoublingArticleOmega {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) :
    ContDiff ℝ ∞ (filledDoublingArticleOmega d) := by
  have he : (fun p : ℝ × ℝ => neckEuclideanCoordinates (filledDoublingAnnulus d p.1 p.2))=
      (fun p => euclideanCatenoid (filledDoublingWaist d) p-filledDoublingAmbientOffset d) := by
    funext p
    rw [filledDoublingAnnulus_eq_scaled_translation,map_sub]
    rfl
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => neckEuclideanCoordinates (filledDoublingAnnulus d p.1 p.2)) := by
    rw [he]
    exact ((contDiff_euclideanCatenoid _).sub contDiff_const).of_le (by simp)
  rw [contDiff_iff_contDiffAt]
  intro p
  exact (contDiffAt_articleOmega (by
    rw [← filledDoublingNativeImmersion_toFun hd0 hd]
    exact filledDoublingNativeImmersion_ne_zero hd0 hd p)).comp p hc.contDiffAt

theorem filledDoublingArticleOmega_boundary {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) (θ : ℝ) :
    filledDoublingArticleOmega d (filledDoublingA d,θ)=1 := by
  have hn : ‖(filledDoublingNativeImmersion hd0 hd).toFun (filledDoublingA d,θ)‖=1 := by
    have hs := filledDoublingNativeImmersion_norm_sq hd0 hd (filledDoublingA d) θ
    rw [filledDoublingRadiusSq_boundary hd0 hd] at hs
    nlinarith only [hs,norm_nonneg ((filledDoublingNativeImmersion hd0 hd).toFun (filledDoublingA d,θ))]
  rw [filledDoublingArticleOmega_native hd0 hd,articleOmega_collar (filledDoublingNativeImmersion_ne_zero hd0 hd _) (by rw [hn]; norm_num),hn]
  norm_num

end Steklov.Realization.Analytic
