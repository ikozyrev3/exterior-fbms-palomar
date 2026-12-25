module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedPoissonDefects
public import SteklovLean.Realization.Analytic.NeckGlobalMixedNearAngularHolder
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonNearAngularHolder

@[expose] public section

/-! Exact anchored conjugation and same-exponent angular increments of
actual left radial and mixed singular near integrals. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_c7410935_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_reflectedDefect_anchor (t L s : ℝ) {r : ℝ}
    (hr : 0<r) (hs : t-L≤s-r) (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialDefect (globalReflectionSource (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t L)) (-s) r θ=Real.exp (δ*t)*globalPoissonRadialDefect (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)) (-s) r θ := by
  unfold globalPoissonRadialDefect
  simp_rw [globalSourceAngularSlice_reflection]
  rw [neg_neg,show -(-s+r)=s-r by ring,
    filledCylinderWeightedFlatAnchorSource_slice hα hα1 hc hd ha hδ hδ1 f t L s (by linarith),
    filledCylinderWeightedFlatAnchorSource_slice hα hα1 hc hd ha hδ hδ1 f t L (s-r) hs,
    ← smul_sub,circlePoissonRadialValue_smul]
  ring

theorem filledCylinderWeighted_reflectedNear_anchor (t L s : ℝ) {ε : ℝ}
    (hε : 0≤ε) (hs : t-L≤s-ε) (θ : AddCircle (2*Real.pi)) :
    globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t L)) ε (-s) θ=Real.exp (δ*t)*globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)) ε (-s) θ := by
  rw [globalPoissonRadialNearIntegral_value hα _ _ hε,globalPoissonRadialNearIntegral_value hα _ _ hε]
  rw [intervalIntegral.integral_of_le hε,intervalIntegral.integral_of_le hε,← integral_const_mul]
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  exact Filter.Eventually.of_forall (fun r hr => filledCylinderWeighted_reflectedDefect_anchor hα hα1 hc hd ha hδ hδ1 f t L s hr.1 (by linarith [hr.2]) θ)

theorem filledCylinderWeighted_mixedDefect_anchor (t L s : ℝ) {r : ℝ}
    (hr : 0<r) (hs : t-L≤s-r) (θ : AddCircle (2*Real.pi)) :
    globalPoissonMixedDefect (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t L) s r θ=Real.exp (δ*t)*globalPoissonMixedDefect (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) s r θ := by
  unfold globalPoissonMixedDefect
  rw [    filledCylinderWeightedFlatAnchorSource_slice hα hα1 hc hd ha hδ hδ1 f t L (s-r) hs,
    filledCylinderWeightedFlatAnchorSource_slice hα hα1 hc hd ha hδ hδ1 f t L (s+r) (by linarith),
    ← smul_sub,circlePoissonAngularValue_smul]
  ring

theorem filledCylinderWeighted_mixedNear_anchor (t L s : ℝ) {ε : ℝ}
    (hε : 0≤ε) (hs : t-L≤s-ε) (θ : AddCircle (2*Real.pi)) :
    globalPoissonMixedNearIntegral (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t L) ε s θ=Real.exp (δ*t)*globalPoissonMixedNearIntegral (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) ε s θ := by
  unfold globalPoissonMixedNearIntegral
  rw [intervalIntegral.integral_of_le hε,intervalIntegral.integral_of_le hε,← integral_const_mul]
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  exact Filter.Eventually.of_forall (fun r hr => filledCylinderWeighted_mixedDefect_anchor hα hα1 hc hd ha hδ hδ1 f t L s hr.1 (by linarith [hr.2]) θ)

end
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_reflectedNear_angle (t x : ℝ) {h L : ℝ}
    (hh : 0<h) (hhL : h≤L) (hL : L≤Real.log 2) :
    Real.exp (δ*t)*|globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f)) L (-t) ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f)) L (-t) (x : AddCircle (2*Real.pi))|≤
      (4*Real.exp (δ*L)*(8/(α : ℝ)+24/(1-(α : ℝ))))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h^(α : ℝ) := by
  have hv := abs_globalPoissonRadialNearIntegral_angle_sub_le hα hα1 (globalReflectionSource (filledCylinderWeightedFlatAnchorSource hα hα1.le hc hd hδ hδ1 f t L)) (-t) x hh hhL hL
  rw [filledCylinderWeighted_reflectedNear_anchor hα hα1.le hc hd ha hδ hδ1 f t L t (hh.le.trans hhL) le_rfl,
    filledCylinderWeighted_reflectedNear_anchor hα hα1.le hc hd ha hδ hδ1 f t L t (hh.le.trans hhL) le_rfl,
    ← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at hv
  have hC : 0≤8/(α : ℝ)+24/(1-(α : ℝ)) := by positivity
  have hn := norm_filledCylinderWeightedFlatAnchorSource_le hα hα1.le hc hd hδ hδ1 f t L
  have hn := (norm_globalReflectionSource_le (filledCylinderWeightedFlatAnchorSource hα hα1.le hc hd hδ hδ1 f t L)).trans hn
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC)
    (Real.rpow_nonneg hh.le (α : ℝ))
  exact hv.trans (by convert hm using 1 <;> ring)

theorem filledCylinderWeighted_mixedNear_angle (t x : ℝ) {h L : ℝ}
    (hh : 0<h) (hhL : h≤L) (hL : L≤Real.log 2) :
    Real.exp (δ*t)*|globalPoissonMixedNearIntegral (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) L t ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonMixedNearIntegral (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) L t (x : AddCircle (2*Real.pi))|≤
      (4*Real.exp (δ*L)*(4/(α : ℝ)+24/(1-(α : ℝ))))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h^(α : ℝ) := by
  have hv := abs_globalPoissonMixedNearIntegral_angle_sub_le hα hα1 (filledCylinderWeightedFlatAnchorSource hα hα1.le hc hd hδ hδ1 f t L) t x hh hhL hL
  rw [filledCylinderWeighted_mixedNear_anchor hα hα1.le hc hd ha hδ hδ1 f t L t (hh.le.trans hhL) le_rfl,
    filledCylinderWeighted_mixedNear_anchor hα hα1.le hc hd ha hδ hδ1 f t L t (hh.le.trans hhL) le_rfl,
    ← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at hv
  have hC : 0≤4/(α : ℝ)+24/(1-(α : ℝ)) := by positivity
  have hn := norm_filledCylinderWeightedFlatAnchorSource_le hα hα1.le hc hd hδ hδ1 f t L
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC)
    (Real.rpow_nonneg hh.le (α : ℝ))
  exact hv.trans (by convert hm using 1 <;> ring)

end
end Steklov.Realization.Analytic
