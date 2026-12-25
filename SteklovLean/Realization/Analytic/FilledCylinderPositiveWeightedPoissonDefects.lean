module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedFlatLocalBounds
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedPoissonDefects

@[expose] public section

/-! Actual weighted flat Poisson estimates for every c>0 with d=1-2*c^2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_605551d1_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderWeightedFlatAnchorSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (t L : ℝ) : Source GlobalAngularCylinder α :=
  anchoredFrozenDecaySource hα1 hδ hδ1 a t L
    (filledCylinderHigherWeightedFlatGlobalSource_positive hα hα1 hc hcritical hδ hδ1 f)

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem norm_filledCylinderWeightedFlatAnchorSource_le_positive (t L : ℝ) :
    ‖filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t L‖≤
      4*Real.exp (δ*L)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
  apply (norm_anchoredFrozenDecaySource_le hα1 hδ hδ1 a t L _).trans
  exact mul_le_mul_of_nonneg_left
    (norm_filledCylinderHigherWeightedFlatGlobalSource_le_positive hα hα1 hc hcritical hδ hδ1 f) (by positivity)

theorem filledCylinderWeightedFlatAnchorSource_slice_positive (t L s : ℝ) (hs : t-L≤s) :
    globalSourceAngularSlice (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t L) s=
      Real.exp (δ*t) • globalSourceAngularSlice (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) s := by
  ext θ
  change values (anchoredFrozenDecaySource hα1 hδ hδ1 a t L
    (filledCylinderHigherWeightedFlatGlobalSource_positive hα hα1 hc hcritical hδ hδ1 f)) (s,θ)=_
  rw [anchoredFrozenDecaySource_values hα1 hδ hδ1 a t L _ (s,θ) hs]
  change _=Real.exp (δ*t)*values (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) (s,θ)
  rw [filledCylinderHigherFlatGlobalSource_eq_frozen_positive hα hα1 hc hcritical ha hδ hδ1 f]


theorem filledCylinderWeighted_reflectedDefect_scale_positive (t : ℝ) {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialDefect (globalReflectionSource (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t r)) (-t) r θ=
      Real.exp (δ*t)*globalPoissonRadialDefect (globalReflectionSource
        (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)) (-t) r θ := by
  unfold globalPoissonRadialDefect
  simp_rw [globalSourceAngularSlice_reflection]
  rw [neg_neg,show -(-t+r)=t-r by ring,
    filledCylinderWeightedFlatAnchorSource_slice_positive hα hα1 hc hcritical ha hδ hδ1 f t r t (by linarith),
    filledCylinderWeightedFlatAnchorSource_slice_positive hα hα1 hc hcritical ha hδ hδ1 f t r (t-r) le_rfl,
    ← smul_sub,circlePoissonRadialValue_smul]
  ring

theorem filledCylinderWeighted_mixedDefect_scale_positive (t : ℝ) {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    globalPoissonMixedDefect (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t r) t r θ=
      Real.exp (δ*t)*globalPoissonMixedDefect (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) t r θ := by
  unfold globalPoissonMixedDefect
  rw [filledCylinderWeightedFlatAnchorSource_slice_positive hα hα1 hc hcritical ha hδ hδ1 f t r (t-r) le_rfl,
    filledCylinderWeightedFlatAnchorSource_slice_positive hα hα1 hc hcritical ha hδ hδ1 f t r (t+r) (by linarith),
    ← smul_sub,circlePoissonAngularValue_smul]
  ring

theorem filledCylinderWeighted_anchor_majorant_positive (t : ℝ) {r : ℝ} (hr : 0<r) :
    ‖filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t r‖*globalPoissonDefectMajorant α r≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectMajorant α δ r := by
  have hN : 0≤(14+8*filledCylinderHigherHolderConstant α)*‖f‖ := by
    have hC := filledCylinderHigherHolderConstant_nonneg α
    positivity
  apply (mul_le_mul_of_nonneg_right (norm_filledCylinderWeightedFlatAnchorSource_le_positive hα hα1 hc hcritical hδ hδ1 f t r)
    (globalPoissonDefectMajorant_nonneg α r)).trans
  have h := mul_le_mul_of_nonneg_left (weightedPoissonDefectMajorant_dominates α hδ1 hr) hN
  exact (by convert h using 1 <;> ring)


theorem filledCylinderWeighted_reflectedDefect_majorant_positive (t : ℝ) {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialDefect (globalReflectionSource
      (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)) (-t) r θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectMajorant α δ r := by
  have h := abs_globalPoissonRadialDefect_le_majorant
    (globalReflectionSource (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t r)) (-t) hr θ
  rw [filledCylinderWeighted_reflectedDefect_scale_positive hα hα1 hc hcritical ha hδ hδ1 f t hr θ,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (norm_globalReflectionSource_le _) (globalPoissonDefectMajorant_nonneg α r)).trans
    (filledCylinderWeighted_anchor_majorant_positive hα hα1 hc hcritical hδ hδ1 f t hr))

theorem filledCylinderWeighted_mixedDefect_majorant_positive (t : ℝ) {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonMixedDefect (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) t r θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectMajorant α δ r := by
  have h := abs_globalPoissonMixedDefect_le_majorant (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t r) t hr θ
  rw [filledCylinderWeighted_mixedDefect_scale_positive hα hα1 hc hcritical ha hδ hδ1 f t hr θ,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  exact h.trans (filledCylinderWeighted_anchor_majorant_positive hα hα1 hc hcritical hδ hδ1 f t hr)

end
end Steklov.Realization.Analytic
