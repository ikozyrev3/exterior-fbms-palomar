module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedPoissonDefects
public import SteklovLean.Realization.Analytic.NeckGlobalMixedNearFar
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonAngularTail
public import SteklovLean.Realization.Analytic.WeightedExponentialTail

@[expose] public section

/-! Genuine weighted angular far-tail estimates for both missing Hessian
contributions, with an explicit delta<1 denominator. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_62a228bc_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_reflectedDefect_angle_far (t x y : ℝ) {r : ℝ}
    (hr : 0<r) (hrhalf : Real.exp (-r)≤(1 : ℝ)/2) (hxy : x≤y) :
    Real.exp (δ*t)*|globalPoissonRadialDefect (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)) (-t) r (y : AddCircle (2*Real.pi))-
      globalPoissonRadialDefect (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)) (-t) r (x : AddCircle (2*Real.pi))|≤
      (5440*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(y-x))*Real.exp (-(1-δ)*r) := by
  have h := abs_globalPoissonRadialDefect_angle_sub_far_le (globalReflectionSource (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t r)) (-t) hr hrhalf hxy
  rw [filledCylinderWeighted_reflectedDefect_scale hα hα1 hc hd ha hδ hδ1 f t hr,
    filledCylinderWeighted_reflectedDefect_scale hα hα1 hc hd ha hδ hδ1 f t hr,
    ← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  have hn := (norm_globalReflectionSource_le _).trans
    (norm_filledCylinderWeightedFlatAnchorSource_le hα hα1 hc hd hδ hδ1 f t r)
  have he : Real.exp (δ*r)*Real.exp (-r)=Real.exp (-(1-δ)*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply h.trans
  calc
    _ ≤ 1360*(4*Real.exp (δ*r)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))*(y-x)*Real.exp (-r) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (sub_nonneg.mpr hxy))
        (Real.exp_pos _).le
    _ = _ := by rw [← he]; ring

theorem filledCylinderWeighted_mixedDefect_angle_far (t x y : ℝ) {r : ℝ}
    (hr : 0<r) (hrhalf : Real.exp (-r)≤(1 : ℝ)/2) (hxy : x≤y) :
    Real.exp (δ*t)*|globalPoissonMixedDefect (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) t r (y : AddCircle (2*Real.pi))-
      globalPoissonMixedDefect (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) t r (x : AddCircle (2*Real.pi))|≤
      (1152*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(y-x))*Real.exp (-(1-δ)*r) := by
  have h := abs_globalPoissonMixedDefect_angle_sub_far_le (filledCylinderWeightedFlatAnchorSource hα hα1 hc hd hδ hδ1 f t r) t hr hrhalf hxy
  rw [filledCylinderWeighted_mixedDefect_scale hα hα1 hc hd ha hδ hδ1 f t hr,
    filledCylinderWeighted_mixedDefect_scale hα hα1 hc hd ha hδ hδ1 f t hr,
    ← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  have hn := norm_filledCylinderWeightedFlatAnchorSource_le hα hα1 hc hd hδ hδ1 f t r
  have he : Real.exp (δ*r)*Real.exp (-r)=Real.exp (-(1-δ)*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply h.trans
  calc
    _ ≤ 288*(4*Real.exp (δ*r)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))*(y-x)*Real.exp (-r) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (sub_nonneg.mpr hxy))
        (Real.exp_pos _).le
    _ = _ := by rw [← he]; ring

end

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_reflectedTail_angle (t x y : ℝ) {L : ℝ}
    (hL : Real.log 2≤L) (hxy : x≤y) :
    Real.exp (δ*t)*|globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1.le f)) L (-t) (y : AddCircle (2*Real.pi))-
      globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1.le f)) L (-t) (x : AddCircle (2*Real.pi))|≤
      (5440*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(y-x))*Real.exp (-(1-δ)*L)/(1-δ) := by
  have hL0 : 0≤L := (Real.log_pos (by norm_num : (1 : ℝ)<2)).le.trans hL
  have hi (θ : AddCircle (2*Real.pi)) :=
    (integrableOn_globalPoissonRadialDefect hα (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1.le f)) (-t) θ).mono_set
      (show Ioi L ⊆ Ioi (0 : ℝ) from fun r hr => hL0.trans_lt hr)
  rw [globalPoissonRadialFarTail_value hα _ _ hL0,globalPoissonRadialFarTail_value hα _ _ hL0]
  rw [← integral_sub (hi _) (hi _)]
  apply weightedExponentialTail_integral_bound hδ1
  intro r hr
  have hrhalf : Real.exp (-r)≤(1 : ℝ)/2 := by
    calc
      _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (neg_le_neg (hL.trans hr.le))
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ)<2)]; norm_num
  exact filledCylinderWeighted_reflectedDefect_angle_far hα hα1 hc hd ha hδ hδ1.le f t x y
    (hL0.trans_lt hr) hrhalf hxy

theorem filledCylinderWeighted_mixedTail_angle (t x y : ℝ) {L : ℝ}
    (hL : Real.log 2≤L) (hxy : x≤y) :
    Real.exp (δ*t)*|globalPoissonMixedFarIntegral (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1.le f) L t (y : AddCircle (2*Real.pi))-
      globalPoissonMixedFarIntegral (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1.le f) L t (x : AddCircle (2*Real.pi))|≤
      (1152*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(y-x))*Real.exp (-(1-δ)*L)/(1-δ) := by
  have hL0 : 0≤L := (Real.log_pos (by norm_num : (1 : ℝ)<2)).le.trans hL
  have hi (θ : AddCircle (2*Real.pi)) :=
    (integrableOn_globalPoissonMixedDefect hα (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1.le f) t θ).mono_set
      (show Ioi L ⊆ Ioi (0 : ℝ) from fun r hr => hL0.trans_lt hr)
  unfold globalPoissonMixedFarIntegral
  rw [← integral_sub (hi _) (hi _)]
  apply weightedExponentialTail_integral_bound hδ1
  intro r hr
  have hrhalf : Real.exp (-r)≤(1 : ℝ)/2 := by
    calc
      _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (neg_le_neg (hL.trans hr.le))
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ)<2)]; norm_num
  exact filledCylinderWeighted_mixedDefect_angle_far hα hα1 hc hd ha hδ hδ1.le f t x y
    (hL0.trans_lt hr) hrhalf hxy

end
end Steklov.Realization.Analytic
