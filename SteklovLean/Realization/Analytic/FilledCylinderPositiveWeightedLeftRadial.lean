module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedAngularNear
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedLeftRadial

@[expose] public section

/-! Actual weighted flat Poisson estimates for every c>0 with d=1-2*c^2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_c44cbebc_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_reflectedDefect_radial_far_positive (t s : ℝ) (hts : |t-s|≤1)
    {r : ℝ} (hr : 0<r) (hrhalf : Real.exp (-r)≤(1 : ℝ)/2) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialDefect (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)) (-t) r θ-
      globalPoissonRadialDefect (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f)) (-s) r θ|≤
      (640*Real.exp 1*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*|t-s|^(α : ℝ))*Real.exp (-(1-δ)*r) := by
  have h := abs_globalPoissonRadialDefect_sub_far_le (globalReflectionSource (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t (r+|t-s|))) (-t) (-s) hr hrhalf θ
  rw [filledCylinderWeighted_reflectedDefect_anchor_positive hα hα1 hc hcritical ha hδ hδ1 f t (r+|t-s|) t hr (by have h := abs_nonneg (t-s); linarith),
    filledCylinderWeighted_reflectedDefect_anchor_positive hα hα1 hc hcritical ha hδ hδ1 f t (r+|t-s|) s hr (by have h := le_abs_self (t-s); linarith),
    ← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),show |(-t)-(-s)|=|t-s| by rw [show -t- -s=-(t-s) by ring,abs_neg]] at h
  have hn := (norm_globalReflectionSource_le (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t (r+|t-s|))).trans
    (norm_filledCylinderWeightedFlatAnchorSource_le_positive hα hα1 hc hcritical hδ hδ1 f t (r+|t-s|))
  have he : Real.exp (δ*|t-s|)≤Real.exp 1 :=
    Real.exp_le_exp.mpr ((mul_le_of_le_one_left (abs_nonneg _) hδ1).trans hts)
  have hn' : ‖globalReflectionSource (filledCylinderWeightedFlatAnchorSource_positive hα hα1 hc hcritical hδ hδ1 f t (r+|t-s|))‖≤4*Real.exp 1*Real.exp (δ*r)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
    apply hn.trans
    rw [mul_add,Real.exp_add]
    have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by have hC := filledCylinderHigherHolderConstant_nonneg α; positivity
    nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (Real.exp_pos (δ*r)).le hN)]
  have hexp : Real.exp (δ*r)*Real.exp (-r)=Real.exp (-(1-δ)*r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply h.trans
  calc
    _ ≤ 160*(4*Real.exp 1*Real.exp (δ*r)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))*|t-s|^(α : ℝ)*Real.exp (-r) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn' (by norm_num)) (by positivity)) (Real.exp_pos _).le
    _ = _ := by rw [← hexp]; ring
end
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_reflectedNear_radial_positive (t s : ℝ) (hts : |t-s|≤1) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) θ-
      globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-s) θ|≤
      (4*Real.exp 2*globalPoissonFixedNearRadialConstant α)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*|t-s|^(α : ℝ) := by
  have hL : 0≤Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  have hL1 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  have h := (ContinuousMap.norm_coe_le_norm
    (globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderWeightedFlatAnchorSource_positive hα hα1.le hc hcritical hδ hδ1.le f t (Real.log 2+|t-s|))) (Real.log 2) (-t)-
      globalPoissonRadialNearIntegral (globalReflectionSource (filledCylinderWeightedFlatAnchorSource_positive hα hα1.le hc hcritical hδ hδ1.le f t (Real.log 2+|t-s|))) (Real.log 2) (-s)) θ).trans
        (norm_globalPoissonFixedNear_sub_radial_holder hα hα1 (globalReflectionSource (filledCylinderWeightedFlatAnchorSource_positive hα hα1.le hc hcritical hδ hδ1.le f t (Real.log 2+|t-s|))) (-t) (-s))
  simp only [ContinuousMap.sub_apply,Real.norm_eq_abs] at h
  rw [filledCylinderWeighted_reflectedNear_anchor_positive hα hα1.le hc hcritical ha hδ hδ1.le f t (Real.log 2+|t-s|) t hL (by have h := abs_nonneg (t-s); linarith),
    filledCylinderWeighted_reflectedNear_anchor_positive hα hα1.le hc hcritical ha hδ hδ1.le f t (Real.log 2+|t-s|) s hL (by have h := le_abs_self (t-s); linarith),
    ← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),show |(-t)-(-s)|=|t-s| by rw [show -t- -s=-(t-s) by ring,abs_neg]] at h
  have hn := (norm_globalReflectionSource_le (filledCylinderWeightedFlatAnchorSource_positive hα hα1.le hc hcritical hδ hδ1.le f t (Real.log 2+|t-s|))).trans
    (norm_filledCylinderWeightedFlatAnchorSource_le_positive hα hα1.le hc hcritical hδ hδ1.le f t (Real.log 2+|t-s|))
  have he : Real.exp (δ*(Real.log 2+|t-s|))≤Real.exp 2 := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_of_le_one_left (by positivity : 0≤Real.log 2+|t-s|) hδ1.le).trans (by linarith)
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by have hC := filledCylinderHigherHolderConstant_nonneg α; positivity
  have hn' := hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ)≤4)) hN)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'
    (globalPoissonFixedNearRadialConstant_nonneg hα hα1)) (Real.rpow_nonneg (abs_nonneg (t-s)) (α : ℝ))
  exact h.trans (by convert hm using 1 <;> ring)

theorem filledCylinderWeighted_reflectedTail_radial_positive (t s : ℝ) (hts : |t-s|≤1) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-t) θ-
      globalPoissonRadialFarTail (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (Real.log 2) (-s) θ|≤
      (640*Real.exp 1/(1-δ))*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*|t-s|^(α : ℝ) := by
  have hL : 0≤Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  have hi (u : ℝ) := (integrableOn_globalPoissonRadialDefect hα (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) u θ).mono_set
    (show Ioi (Real.log 2) ⊆ Ioi (0 : ℝ) from fun r hr => hL.trans_lt hr)
  rw [globalPoissonRadialFarTail_value hα _ _ hL,globalPoissonRadialFarTail_value hα _ _ hL,
    ← integral_sub (hi _) (hi _)]
  have h := weightedExponentialTail_integral_bound hδ1
    (640*Real.exp 1*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*|t-s|^(α : ℝ)) t (Real.log 2) _ (by
      intro r hr
      have hrhalf : Real.exp (-r)≤(1 : ℝ)/2 := by
        calc
          _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (neg_le_neg hr.le)
          _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ)<2)]; norm_num
      exact filledCylinderWeighted_reflectedDefect_radial_far_positive hα hα1.le hc hcritical ha hδ hδ1.le f t s hts (hL.trans_lt hr) hrhalf θ)
  have he : Real.exp (-(1-δ)*Real.log 2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by have hC := filledCylinderHigherHolderConstant_nonneg α; positivity
  apply h.trans
  calc
    _ ≤ (640*Real.exp 1*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*|t-s|^(α : ℝ))*1/(1-δ) := by gcongr
    _ = _ := by ring
end

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_reflected_radial_local_positive (t s : ℝ) (hts : |t-s|≤1) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialDefectBochner (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (-t) θ-
      globalPoissonRadialDefectBochner (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) (-s) θ|≤
      weightedReflectedRadialLocalConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*|t-s|^(α : ℝ) := by
  have hn := filledCylinderWeighted_reflectedNear_radial_positive hα hα1 hc hcritical ha hδ hδ1 f t s hts θ
  have ht := filledCylinderWeighted_reflectedTail_radial_positive hα hα1 hc hcritical ha hδ hδ1 f t s hts θ
  have hL : 0≤Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  rw [globalPoissonRadialDefectBochner_eq_near_add_tail hα (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) hL (-t),
    globalPoissonRadialDefectBochner_eq_near_add_tail hα (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f)) hL (-s)]
  simp only [ContinuousMap.add_apply]
  have he (x y z w : ℝ) : x+y-(z+w)=(x-z)+(y-w) := by ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le).trans
  unfold weightedReflectedRadialLocalConstant
  nlinarith only [hn,ht]
end
end Steklov.Realization.Analytic
