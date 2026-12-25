module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedPoissonDefects
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonJointHolder

@[expose] public section

/-! Actual weighted flat Poisson estimates for every c>0 with d=1-2*c^2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_e91c9cb7_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_rightDefect_anchor_positive (t L s : ℝ) (hs : t-L≤s)
    {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialDefect (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t L) s r θ=
      Real.exp (δ*t)*globalPoissonRadialDefect (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) s r θ := by
  unfold globalPoissonRadialDefect
  rw [filledCylinderWeightedFlatAnchorSource_slice_positive hα hα1 hc hcritical ha hδ hδ1 f t L s hs,
    filledCylinderWeightedFlatAnchorSource_slice_positive hα hα1 hc hcritical ha hδ hδ1 f t L (s+r) (by linarith),
    ← smul_sub,circlePoissonRadialValue_smul]
  ring

theorem filledCylinderWeighted_rightIntegral_anchor_positive (t L s : ℝ) (hs : t-L≤s)
    (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialDefectIntegral (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t L) s θ=
      Real.exp (δ*t)*globalPoissonRadialDefectIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) s θ := by
  unfold globalPoissonRadialDefectIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall (fun r hr => filledCylinderWeighted_rightDefect_anchor_positive hα hα1 hc hcritical ha hδ hδ1 f t L s hs hr θ)

theorem filledCylinderWeighted_rightBochner_anchor_positive (t L s : ℝ) (hs : t-L≤s)
    (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialDefectBochner (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t L) s θ=
      Real.exp (δ*t)*globalPoissonRadialDefectBochner (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) s θ := by
  rw [globalPoissonRadialDefectBochner_value hα,globalPoissonRadialDefectBochner_value hα]
  exact filledCylinderWeighted_rightIntegral_anchor_positive hα hα1 hc hcritical ha hδ hδ1 f t L s hs θ

theorem filledCylinderWeighted_rightBochner_point_bound_positive (t : ℝ) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialDefectBochner (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) t θ|≤
      (4*globalPoissonDefectBound α)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
  have h := abs_globalPoissonRadialDefectIntegral_le hα
    (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t 0) t θ
  rw [filledCylinderWeighted_rightIntegral_anchor_positive hα hα1 hc hcritical ha hδ hδ1 f t 0 t (by simp),
    abs_mul,abs_of_pos (Real.exp_pos _),← globalPoissonRadialDefectBochner_value hα] at h
  have hn := norm_filledCylinderWeightedFlatAnchorSource_le_positive hα hα1 hc hcritical hδ hδ1 f t 0
  simp only [mul_zero,Real.exp_zero,mul_one] at hn
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hn (globalPoissonDefectBound_nonneg α)])

end

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_rightBochner_anchored_holder_positive (t L : ℝ)
    (p z : GlobalAngularCylinder) (hp : t-L≤p.1) (hz : t-L≤z.1) :
    Real.exp (δ*t)*|globalPoissonRadialDefectBochner (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f) p.1 p.2-
      globalPoissonRadialDefectBochner (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f) z.1 z.2|≤
      (4*Real.exp (δ*L)*globalPoissonJointHolderConstant α)*
        ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(dist p z)^(α : ℝ) := by
  have h := abs_globalPoissonRadialDefectBochner_joint_sub_holder_le hα hα1
    (filledCylinderWeightedFlatAnchorSource_positive hα hα1.le hc hcritical hδ hδ1 f t L) p z
  rw [filledCylinderWeighted_rightBochner_anchor_positive hα hα1.le hc hcritical ha hδ hδ1 f t L p.1 hp,
    filledCylinderWeighted_rightBochner_anchor_positive hα hα1.le hc hcritical ha hδ hδ1 f t L z.1 hz,
    ← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  have hJ : 0≤globalPoissonJointHolderConstant α :=
    add_nonneg (globalPoissonRadialHolderConstant_nonneg hα hα1) (globalPoissonAngularHolderConstant_nonneg hα hα1)
  have hn := norm_filledCylinderWeightedFlatAnchorSource_le_positive hα hα1.le hc hcritical hδ hδ1 f t L
  apply h.trans
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hJ)
    (Real.rpow_nonneg (dist_nonneg : 0≤dist p z) (α : ℝ))
  convert hm using 1 <;> ring


end
end Steklov.Realization.Analytic
