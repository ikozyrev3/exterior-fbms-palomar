module

public import SteklovLean.Realization.Analytic.FilledDoublingAnnulusMetric
public import SteklovLean.Realization.Analytic.NeckPhysicalSurfaceMetric

@[expose] public section

/-! Actual physical coordinate charts of the article annulus and uniform
ellipticity after scaling by lambda at the unit-cylinder patch base. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Set
open SteklovLean.CatenoidHarmonicEndData (dot3)

def filledDoublingPhysicalChart (d r θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  filledDoublingAnnulus d (p.1/r) (θ+p.2/r)

theorem filledDoublingPhysicalChart_eq_translation (d r θ : ℝ) (p : ℝ × ℝ) :
    filledDoublingPhysicalChart d r θ p=physicalCatenoidChart (filledDoublingWaist d) r θ p-
      (0,0,filledDoublingWaist d*filledDoublingA d-Real.sqrt (1-(filledDoublingC d)^2)) :=
  filledDoublingAnnulus_eq_scaled_translation d _ _

theorem hasDerivAt_filledDoublingPhysicalChart_radial (d r θ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun x => filledDoublingPhysicalChart d r θ (x,p.2))
      (physicalCatenoidRadialTangent (filledDoublingWaist d) r θ p) p.1 := by
  have h := (hasDerivAt_physicalCatenoidChart_radial (filledDoublingWaist d) r θ p).sub_const
    (0,0,filledDoublingWaist d*filledDoublingA d-Real.sqrt (1-(filledDoublingC d)^2))
  simpa only [filledDoublingPhysicalChart_eq_translation] using! h

theorem hasDerivAt_filledDoublingPhysicalChart_angular (d r θ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun y => filledDoublingPhysicalChart d r θ (p.1,y))
      (physicalCatenoidAngularTangent (filledDoublingWaist d) r θ p) p.2 := by
  have h := (hasDerivAt_physicalCatenoidChart_angular (filledDoublingWaist d) r θ p).sub_const
    (0,0,filledDoublingWaist d*filledDoublingA d-Real.sqrt (1-(filledDoublingC d)^2))
  simpa only [filledDoublingPhysicalChart_eq_translation] using! h

theorem filledDoublingPhysicalChart_metric (d r θ : ℝ) (p : ℝ × ℝ) :
    let Ts := deriv (fun x => filledDoublingPhysicalChart d r θ (x,p.2)) p.1
    let Tθ := deriv (fun y => filledDoublingPhysicalChart d r θ (p.1,y)) p.2
    dot3 Ts Ts=(filledDoublingScale d (p.1/r))^2/r^2 ∧
      dot3 Tθ Tθ=(filledDoublingScale d (p.1/r))^2/r^2 ∧ dot3 Ts Tθ=0 := by
  dsimp only
  rw [(hasDerivAt_filledDoublingPhysicalChart_radial d r θ p).deriv,
    (hasDerivAt_filledDoublingPhysicalChart_angular d r θ p).deriv]
  simpa only [filledDoubling_metric_eq_scale] using
    physicalCatenoidChart_first_fundamental_form (filledDoublingWaist d) r θ p


end Steklov.Realization.Analytic
