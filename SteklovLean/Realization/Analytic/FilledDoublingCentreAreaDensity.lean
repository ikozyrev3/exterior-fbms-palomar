module

public import SteklovLean.Realization.Analytic.FilledDoublingOrthonormalFrame
public import SteklovLean.Realization.Analytic.FilledDoublingPhysicalMetric

@[expose] public section

/-! Parametrized surface area in physical centre coordinates, derived
from the actual first fundamental form rather than a supplied density. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck Set
open SteklovLean.CatenoidHarmonicEndData (dot3)

def filledDoublingCentreSurface (d k : ℝ) (base p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  filledDoublingPhysicalChart d k base.2 (k*base.1+p.1,p.2)

def filledDoublingCentreAreaDensity (d k : ℝ) (base p : ℝ × ℝ) : ℝ :=
  let X := deriv (fun x => filledDoublingCentreSurface d k base (x,p.2)) p.1
  let Y := deriv (fun y => filledDoublingCentreSurface d k base (p.1,y)) p.2
  Real.sqrt (dot3 X X*dot3 Y Y-(dot3 X Y)^2)


theorem filledDoublingCentreSurface_first_form {d k : ℝ} (hk : 0<k) (base p : ℝ × ℝ) :
    let X := deriv (fun x => filledDoublingCentreSurface d k base (x,p.2)) p.1
    let Y := deriv (fun y => filledDoublingCentreSurface d k base (p.1,y)) p.2
    let a := (filledDoublingScale d (base.1+p.1/k))^2/k^2
    dot3 X X=a ∧ dot3 Y Y=a ∧ dot3 X Y=0 := by
  have htrans : HasDerivAt (fun x : ℝ => k*base.1+x) 1 p.1 :=
    (hasDerivAt_id p.1).const_add (k*base.1)
  have houter : HasDerivAt (fun x : ℝ => filledDoublingPhysicalChart d k base.2 (x,p.2))
      (physicalCatenoidRadialTangent (filledDoublingWaist d) k base.2 (k*base.1+p.1,p.2)) (k*base.1+p.1) :=
    hasDerivAt_filledDoublingPhysicalChart_radial d k base.2 (k*base.1+p.1,p.2)
  have hx := houter.scomp p.1 htrans
  have hxd : deriv (fun x => filledDoublingCentreSurface d k base (x,p.2)) p.1=
      physicalCatenoidRadialTangent (filledDoublingWaist d) k base.2 (k*base.1+p.1,p.2) := by
    simpa only [filledDoublingCentreSurface,one_smul,Function.comp_def] using hx.deriv
  have hyd := (hasDerivAt_filledDoublingPhysicalChart_angular d k base.2 (k*base.1+p.1,p.2)).deriv
  have h := filledDoublingPhysicalChart_metric d k base.2 (k*base.1+p.1,p.2)
  dsimp only at h ⊢
  rw [hxd]
  dsimp only [filledDoublingCentreSurface]
  rw [hyd]
  rw [(hasDerivAt_filledDoublingPhysicalChart_radial d k base.2 (k*base.1+p.1,p.2)).deriv,
    (hasDerivAt_filledDoublingPhysicalChart_angular d k base.2 (k*base.1+p.1,p.2)).deriv] at h
  have he : (k*base.1+p.1)/k=base.1+p.1/k := by field_simp [hk.ne']
  rw [he] at h
  exact h

theorem filledDoublingCentreAreaDensity_formula {d k : ℝ} (hk : 0<k) (base p : ℝ × ℝ) :
    filledDoublingCentreAreaDensity d k base p=(filledDoublingScale d (base.1+p.1/k))^2/k^2 := by
  obtain ⟨hx,hy,hxy⟩ := filledDoublingCentreSurface_first_form (d := d) hk base p
  dsimp only [filledDoublingCentreAreaDensity]
  rw [hx,hy,hxy,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,← pow_two]
  exact Real.sqrt_sq (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem filledDoublingCentreAreaDensity_pos {d k : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (hk : 0<k) (base p : ℝ × ℝ) : 0<filledDoublingCentreAreaDensity d k base p := by
  rw [filledDoublingCentreAreaDensity_formula hk]
  exact div_pos (sq_pos_of_pos (filledDoublingScale_pos_all hd0 hd _)) (sq_pos_of_pos hk)

theorem filledDoublingCentreAreaDensity_continuous {d k : ℝ} (hk : 0<k) (base : ℝ × ℝ) :
    Continuous (filledDoublingCentreAreaDensity d k base) := by
  have he : filledDoublingCentreAreaDensity d k base=
      fun p : ℝ × ℝ => (filledDoublingScale d (base.1+p.1/k))^2/k^2 :=
    funext (filledDoublingCentreAreaDensity_formula hk base)
  rw [he]
  unfold filledDoublingScale
  fun_prop

end Steklov.Realization.Analytic
