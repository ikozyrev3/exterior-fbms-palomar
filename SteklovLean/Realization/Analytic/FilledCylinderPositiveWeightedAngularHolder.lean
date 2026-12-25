module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedAngularNear
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedAngularTails
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedPoissonIntegrals
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedAngularHolder

@[expose] public section

/-! Actual weighted flat Poisson estimates for every c>0 with d=1-2*c^2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_d7422566_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_reflected_angle_small_positive (t x : ℝ) {h : ℝ}
    (hh : 0<h) (hhL : h≤Real.log 2) :
    Real.exp (δ*t)*|globalPoissonRadialDefectBochner (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (-t) ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonRadialDefectBochner (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (-t) (x : AddCircle (2*Real.pi))|≤
      (8*(8/(α : ℝ)+24/(1-(α : ℝ)))+5440/(1-δ))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h^(α : ℝ) := by
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ)<2)
  have hL1 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
    have hC := filledCylinderHigherHolderConstant_nonneg α
    positivity
  have hC : 0≤8/(α : ℝ)+24/(1-(α : ℝ)) := by positivity
  have hn := filledCylinderWeighted_reflectedNear_angle_positive hα hα1 hc hcritical ha hδ hδ1.le f t x hh hhL le_rfl
  have he : Real.exp (δ*Real.log 2)≤2 :=
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left hL.le hδ1.le)).trans_eq
      (Real.exp_log (by norm_num : (0 : ℝ)<2))
  have hn' : Real.exp (δ*t)*|globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) (x : AddCircle (2*Real.pi))|≤
      (8*(8/(α : ℝ)+24/(1-(α : ℝ))))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h^(α : ℝ) := by
    apply hn.trans
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ)≤4)) hC) hN)
      (Real.rpow_nonneg hh.le (α : ℝ))
    convert hm using 1 <;> ring
  have ht := filledCylinderWeighted_reflectedTail_angle_positive hα hα1.le hc hcritical ha hδ hδ1 f t x (x+h) (L := Real.log 2) le_rfl (by linarith)
  rw [show x+h-x=h by ring] at ht
  have hefar : Real.exp (-(1-δ)*Real.log 2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow : h≤h^(α : ℝ) := Real.self_le_rpow_of_le_one hh.le (hhL.trans hL1) hα1.le
  have ht' : Real.exp (δ*t)*|globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) (x : AddCircle (2*Real.pi))|≤
      (5440/(1-δ))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h^(α : ℝ) := by
    apply ht.trans
    calc
      _ ≤ (5440*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h)*1/(1-δ) := by gcongr
      _ = (5440/(1-δ))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [globalPoissonRadialDefectBochner_eq_near_add_tail hα (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) hL.le (-t)]
  simp only [ContinuousMap.add_apply]
  rw [show globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) ((x+h) : AddCircle (2*Real.pi))+
      globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) ((x+h) : AddCircle (2*Real.pi))-
      (globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) (x : AddCircle (2*Real.pi))+
      globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) (x : AddCircle (2*Real.pi)))=
      (globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) (x : AddCircle (2*Real.pi)))+
      (globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) (x : AddCircle (2*Real.pi))) by ring]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le).trans
    (by nlinarith only [hn',ht'])

theorem filledCylinderWeighted_reflected_angle_holder_positive (t : ℝ) (θ φ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialDefectBochner (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (-t) θ-globalPoissonRadialDefectBochner (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (-t) φ|≤
      weightedReflectedAngularHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(dist θ φ)^(α : ℝ) := by
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
    have hC := filledCylinderHigherHolderConstant_nonneg α
    positivity
  have hC : 0≤8*(8/(α : ℝ)+24/(1-(α : ℝ)))+5440/(1-δ) := by positivity
  have hB := weightedPoissonDefectBound_nonneg α δ
  have hb (θ : AddCircle (2*Real.pi)) : |Real.exp (δ*t)*globalPoissonRadialDefectBochner (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (-t) θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectBound α δ := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    rw [globalPoissonRadialDefectBochner_value hα]
    exact filledCylinderWeighted_reflectedIntegral_bound_positive hα hα1.le hc hcritical ha hδ hδ1 f t θ
  have hi (x h : ℝ) (hh : 0<h) (hhL : h≤Real.log 2) :
      |Real.exp (δ*t)*globalPoissonRadialDefectBochner (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (-t) ((x+h) : AddCircle (2*Real.pi))-
      Real.exp (δ*t)*globalPoissonRadialDefectBochner (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (-t) (x : AddCircle (2*Real.pi))|≤
      ((8*(8/(α : ℝ)+24/(1-(α : ℝ)))+5440/(1-δ))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))*h^(α : ℝ) := by
    rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact filledCylinderWeighted_reflected_angle_small_positive hα hα1 hc hcritical ha hδ hδ1 f t x hh hhL
  have h := circle_holder_of_local_positive_increments hα (Real.log_pos (by norm_num : (1 : ℝ)<2))
    (mul_nonneg hN hB) (mul_nonneg hC hN) _ hb hi θ φ
  rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  convert h using 1 <;> unfold weightedReflectedAngularHolderConstant <;> ring

theorem filledCylinderWeighted_mixed_angle_small_positive (t x : ℝ) {h : ℝ}
    (hh : 0<h) (hhL : h≤Real.log 2) :
    Real.exp (δ*t)*|globalPoissonMixedDefectIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) t ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonMixedDefectIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) t (x : AddCircle (2*Real.pi))|≤
      (8*(4/(α : ℝ)+24/(1-(α : ℝ)))+1152/(1-δ))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h^(α : ℝ) := by
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ)<2)
  have hL1 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
    have hC := filledCylinderHigherHolderConstant_nonneg α
    positivity
  have hC : 0≤4/(α : ℝ)+24/(1-(α : ℝ)) := by positivity
  have hn := filledCylinderWeighted_mixedNear_angle_positive hα hα1 hc hcritical ha hδ hδ1.le f t x hh hhL le_rfl
  have he : Real.exp (δ*Real.log 2)≤2 :=
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left hL.le hδ1.le)).trans_eq
      (Real.exp_log (by norm_num : (0 : ℝ)<2))
  have hn' : Real.exp (δ*t)*|globalPoissonMixedNearIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonMixedNearIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t (x : AddCircle (2*Real.pi))|≤
      (8*(4/(α : ℝ)+24/(1-(α : ℝ))))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h^(α : ℝ) := by
    apply hn.trans
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ)≤4)) hC) hN)
      (Real.rpow_nonneg hh.le (α : ℝ))
    convert hm using 1 <;> ring
  have ht := filledCylinderWeighted_mixedTail_angle_positive hα hα1.le hc hcritical ha hδ hδ1 f t x (x+h) (L := Real.log 2) le_rfl (by linarith)
  rw [show x+h-x=h by ring] at ht
  have hefar : Real.exp (-(1-δ)*Real.log 2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow : h≤h^(α : ℝ) := Real.self_le_rpow_of_le_one hh.le (hhL.trans hL1) hα1.le
  have ht' : Real.exp (δ*t)*|globalPoissonMixedFarIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonMixedFarIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t (x : AddCircle (2*Real.pi))|≤
      (1152/(1-δ))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h^(α : ℝ) := by
    apply ht.trans
    calc
      _ ≤ (1152*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h)*1/(1-δ) := by gcongr
      _ = (1152/(1-δ))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [globalPoissonMixedDefectIntegral_split hα (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) hL.le t,globalPoissonMixedDefectIntegral_split hα (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) hL.le t]
  rw [show globalPoissonMixedNearIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t ((x+h) : AddCircle (2*Real.pi))+
      globalPoissonMixedFarIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t ((x+h) : AddCircle (2*Real.pi))-
      (globalPoissonMixedNearIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t (x : AddCircle (2*Real.pi))+
      globalPoissonMixedFarIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t (x : AddCircle (2*Real.pi)))=
      (globalPoissonMixedNearIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonMixedNearIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t (x : AddCircle (2*Real.pi)))+
      (globalPoissonMixedFarIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t ((x+h) : AddCircle (2*Real.pi))-
      globalPoissonMixedFarIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (Real.log 2) t (x : AddCircle (2*Real.pi))) by ring]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le).trans
    (by nlinarith only [hn',ht'])

theorem filledCylinderWeighted_mixed_angle_holder_positive (t : ℝ) (θ φ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonMixedDefectIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) t θ-globalPoissonMixedDefectIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) t φ|≤
      weightedMixedAngularHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(dist θ φ)^(α : ℝ) := by
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
    have hC := filledCylinderHigherHolderConstant_nonneg α
    positivity
  have hC : 0≤8*(4/(α : ℝ)+24/(1-(α : ℝ)))+1152/(1-δ) := by positivity
  have hB := weightedPoissonDefectBound_nonneg α δ
  have hb (θ : AddCircle (2*Real.pi)) : |Real.exp (δ*t)*globalPoissonMixedDefectIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) t θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectBound α δ := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact filledCylinderWeighted_mixedIntegral_bound_positive hα hα1.le hc hcritical ha hδ hδ1 f t θ
  have hi (x h : ℝ) (hh : 0<h) (hhL : h≤Real.log 2) :
      |Real.exp (δ*t)*globalPoissonMixedDefectIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) t ((x+h) : AddCircle (2*Real.pi))-
      Real.exp (δ*t)*globalPoissonMixedDefectIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) t (x : AddCircle (2*Real.pi))|≤
      ((8*(4/(α : ℝ)+24/(1-(α : ℝ)))+1152/(1-δ))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))*h^(α : ℝ) := by
    rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact filledCylinderWeighted_mixed_angle_small_positive hα hα1 hc hcritical ha hδ hδ1 f t x hh hhL
  have h := circle_holder_of_local_positive_increments hα (Real.log_pos (by norm_num : (1 : ℝ)<2))
    (mul_nonneg hN hB) (mul_nonneg hC hN) _ hb hi θ φ
  rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at h
  convert h using 1 <;> unfold weightedMixedAngularHolderConstant <;> ring

end
end Steklov.Realization.Analytic
