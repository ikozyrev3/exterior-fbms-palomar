module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedFlatLocalBounds
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonValueScaling
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedIntegral
public import SteklovLean.Realization.Analytic.NeckGlobalSourceReflection
public import SteklovLean.Realization.Analytic.WeightedPoissonMajorant

@[expose] public section

/-! Actual exponential conjugation and integrable domination of the
right/left radial and mixed Poisson defects of the concrete flat RHS. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_438db0b7_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderWeightedFlatAnchorSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (t L : ℝ) : Source GlobalAngularCylinder α :=
  anchoredFrozenDecaySource hα1 hδ hδ1 a t L
    (filledCylinderHigherWeightedFlatGlobalSource hα hα1 hc hd hδ hδ1 f)

theorem globalSourceAngularSlice_reflection {α : ℝ≥0} (q : Source GlobalAngularCylinder α) (s : ℝ) :
    globalSourceAngularSlice (globalReflectionSource q) s=globalSourceAngularSlice q (-s) := by
  ext θ
  rfl

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem norm_filledCylinderWeightedFlatAnchorSource_le (t L : ℝ) :
    ‖filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t L‖≤
      4*Real.exp (δ*L)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
  apply (norm_anchoredFrozenDecaySource_le hα1 hδ hδ1 a t L _).trans
  exact mul_le_mul_of_nonneg_left
    (norm_filledCylinderHigherWeightedFlatGlobalSource_le hα hα1 hc hd hδ hδ1 f) (by positivity)

theorem filledCylinderWeightedFlatAnchorSource_slice (t L s : ℝ) (hs : t-L≤s) :
    globalSourceAngularSlice (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t L) s=
      Real.exp (δ*t) • globalSourceAngularSlice (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) s := by
  ext θ
  change values (anchoredFrozenDecaySource hα1 hδ hδ1 a t L
    (filledCylinderHigherWeightedFlatGlobalSource hα hα1 hc hd hδ hδ1 f)) (s,θ)=_
  rw [anchoredFrozenDecaySource_values hα1 hδ hδ1 a t L _ (s,θ) hs]
  change _=Real.exp (δ*t)*values (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) (s,θ)
  rw [filledCylinderHigherFlatGlobalSource_eq_frozen hα hα1 hc hd ha hδ hδ1 f]


theorem filledCylinderWeighted_reflectedDefect_scale (t : ℝ) {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialDefect (globalReflectionSource (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t r)) (-t) r θ=
      Real.exp (δ*t)*globalPoissonRadialDefect (globalReflectionSource
        (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)) (-t) r θ := by
  unfold globalPoissonRadialDefect
  simp_rw [globalSourceAngularSlice_reflection]
  rw [neg_neg,show -(-t+r)=t-r by ring,
    filledCylinderWeightedFlatAnchorSource_slice hα hα1 hc hd ha hδ hδ1 f t r t (by linarith),
    filledCylinderWeightedFlatAnchorSource_slice hα hα1 hc hd ha hδ hδ1 f t r (t-r) le_rfl,
    ← smul_sub,circlePoissonRadialValue_smul]
  ring

theorem filledCylinderWeighted_mixedDefect_scale (t : ℝ) {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    globalPoissonMixedDefect (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t r) t r θ=
      Real.exp (δ*t)*globalPoissonMixedDefect (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) t r θ := by
  unfold globalPoissonMixedDefect
  rw [filledCylinderWeightedFlatAnchorSource_slice hα hα1 hc hd ha hδ hδ1 f t r (t-r) le_rfl,
    filledCylinderWeightedFlatAnchorSource_slice hα hα1 hc hd ha hδ hδ1 f t r (t+r) (by linarith),
    ← smul_sub,circlePoissonAngularValue_smul]
  ring

theorem filledCylinderWeighted_anchor_majorant (t : ℝ) {r : ℝ} (hr : 0<r) :
    ‖filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t r‖*globalPoissonDefectMajorant α r≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectMajorant α δ r := by
  have hN : 0≤(14+8*filledCylinderHigherHolderConstant α)*‖f‖ := by
    have hC := filledCylinderHigherHolderConstant_nonneg α
    positivity
  apply (mul_le_mul_of_nonneg_right (norm_filledCylinderWeightedFlatAnchorSource_le hα hα1 hc hd hδ hδ1 f t r)
    (globalPoissonDefectMajorant_nonneg α r)).trans
  have h := mul_le_mul_of_nonneg_left (weightedPoissonDefectMajorant_dominates α hδ1 hr) hN
  exact (by convert h using 1 <;> ring)


theorem filledCylinderWeighted_reflectedDefect_majorant (t : ℝ) {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialDefect (globalReflectionSource
      (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)) (-t) r θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectMajorant α δ r := by
  have h := abs_globalPoissonRadialDefect_le_majorant
    (globalReflectionSource (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t r)) (-t) hr θ
  rw [filledCylinderWeighted_reflectedDefect_scale hα hα1 hc hd ha hδ hδ1 f t hr θ,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (norm_globalReflectionSource_le _) (globalPoissonDefectMajorant_nonneg α r)).trans
    (filledCylinderWeighted_anchor_majorant hα hα1 hc hd hδ hδ1 f t hr))

theorem filledCylinderWeighted_mixedDefect_majorant (t : ℝ) {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonMixedDefect (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) t r θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectMajorant α δ r := by
  have h := abs_globalPoissonMixedDefect_le_majorant (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t r) t hr θ
  rw [filledCylinderWeighted_mixedDefect_scale hα hα1 hc hd ha hδ hδ1 f t hr θ,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  exact h.trans (filledCylinderWeighted_anchor_majorant hα hα1 hc hd hδ hδ1 f t hr)

end
end Steklov.Realization.Analytic
