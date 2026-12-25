module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedRadialSource
public import SteklovLean.Realization.Analytic.Holder.RectangleDerivativeEstimate
public import SteklovLean.Realization.Analytic.WholeCylinderFlatMixedDerivative

@[expose] public section

/-! Weighted radial control of the actual mixed Hessian, using genuine
coordinate derivatives and finite differences on rectangles. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_92c2810c_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem exp_height_le_exp_one_mul {δ t r : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1)
    (htr : 0≤t-r) (htr1 : t-r≤1) : Real.exp (δ*t)≤Real.exp 1*Real.exp (δ*r) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := (mul_le_of_le_one_left htr hδ1).trans htr1
  linarith

def weightedMixedRadialLocalConstant (α : ℝ≥0) (δ : ℝ) : ℝ :=
  Real.exp 1*(2*weightedMixedAngularHolderConstant α δ+weightedRadialPoissonHolderConstant α δ)

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_mixed_radial_ordered {s t : ℝ} (hst : s<t) (hst1 : t-s≤1) (θ : ℝ) :
    Real.exp (δ*t)*|globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) t (θ : AddCircle (2*Real.pi))-
      globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) s (θ : AddCircle (2*Real.pi))|≤
      weightedMixedRadialLocalConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(t-s)^(α : ℝ) := by
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by have hC := filledCylinderHigherHolderConstant_nonneg α; positivity
  have hA : 0≤weightedMixedAngularHolderConstant α δ := by
    unfold weightedMixedAngularHolderConstant
    positivity [weightedPoissonDefectBound_nonneg α δ]
  have hR := weightedRadialPoissonHolderConstant_nonneg hα hα1 hδ1
  have hh : 0<t-s := sub_pos.mpr hst
  have hdist (x y : ℝ) : dist (x : AddCircle (2*Real.pi)) (y : AddCircle (2*Real.pi))≤|x-y| := by
    rw [dist_eq_norm,← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  have he (r : ℝ) (hr : r∈Icc s t) : Real.exp (δ*t)≤Real.exp 1*Real.exp (δ*r) :=
    exp_height_le_exp_one_mul hδ hδ1.le (by linarith [hr.2]) (by linarith [hr.1])
  have hb := abs_mixed_radial_sub_le
    (R := fun r x => Real.exp (δ*t)*wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) true r (x : AddCircle (2*Real.pi)))
    (RR := fun r x => Real.exp (δ*t)*globalSymmetricPoissonDefect (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) r (x : AddCircle (2*Real.pi)))
    (M := fun r x => Real.exp (δ*t)*globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) r (x : AddCircle (2*Real.pi))) hst
    (fun r _ x _ => (hasDerivAt_angular_wholeCylinderFlatCircleFirst hα (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) r x).const_mul _)
    (by
      intro r _ x
      let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (x : AddCircle (2*Real.pi))
      simpa only [Function.comp_def] using!
        (L.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_wholeCylinderFlatCircleFirst hα (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) r)).const_mul (Real.exp (δ*t)))
    (B := Real.exp 1*weightedMixedAngularHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(t-s)^(α : ℝ))
    (A := Real.exp 1*weightedRadialPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(t-s)^(α : ℝ))
    (by
      intro r hr x hx
      rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
      have ha := filledCylinderWeighted_mixed_angle_holder hα hα1 hc hd ha hδ hδ1 f r
        (x : AddCircle (2*Real.pi)) (θ : AddCircle (2*Real.pi))
      rw [← globalPoissonMixedDefectBochner_value hα,← globalPoissonMixedDefectBochner_value hα] at ha
      have hd : dist (x : AddCircle (2*Real.pi)) (θ : AddCircle (2*Real.pi))≤t-s :=
        (hdist x θ).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2])
      have ha' := ha.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hd α.property) (mul_nonneg hA hN))
      exact (mul_le_mul_of_nonneg_right (he r hr) (abs_nonneg _)).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ha' (Real.exp_pos (1 : ℝ)).le))
    (by
      intro r hr
      rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
      have h := values_holder_bound (filledCylinderWeightedRadialPoissonSource hα hα1 hc hd ha hδ hδ1 f)
        (r,((θ+(t-s) : ℝ) : AddCircle (2*Real.pi))) (r,(θ : AddCircle (2*Real.pi)))
      rw [filledCylinderWeightedRadialPoissonSource_values,filledCylinderWeightedRadialPoissonSource_values,
        ← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at h
      have hn := norm_filledCylinderWeightedRadialPoissonSource_le hα hα1 hc hd ha hδ hδ1 f
      have hd : dist (r,((θ+(t-s) : ℝ) : AddCircle (2*Real.pi))) (r,(θ : AddCircle (2*Real.pi)))≤t-s := by
        simp only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg)]
        exact (hdist (θ+(t-s)) θ).trans (by rw [add_sub_cancel_left,abs_of_pos hh])
      have h' := h.trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd α.property) (mul_nonneg hR hN)))
      exact (mul_le_mul_of_nonneg_right (he r hr) (abs_nonneg _)).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h' (Real.exp_pos (1 : ℝ)).le))
  rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at hb
  exact hb.trans_eq (by unfold weightedMixedRadialLocalConstant; ring)

theorem filledCylinderWeighted_mixed_radial_local (t s : ℝ) (hts : |t-s|≤1) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) t θ-globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) s θ|≤
      weightedMixedRadialLocalConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*|t-s|^(α : ℝ) := by
  let x := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) θ).val
  have hx : (x : AddCircle (2*Real.pi))=θ := AddCircle.coe_equivIoc (p := 2*Real.pi) (a := -Real.pi) (y := θ)
  rcases lt_trichotomy s t with hst | rfl | hts'
  · have h := filledCylinderWeighted_mixed_radial_ordered hα hα1 hc hd ha hδ hδ1 f hst
      (by simpa only [abs_of_pos (sub_pos.mpr hst)] using hts) x
    simpa only [hx,abs_of_pos (sub_pos.mpr hst)] using h
  · simp only [sub_self,abs_zero,Real.zero_rpow (ne_of_gt hα),mul_zero,le_refl]
  · have h := filledCylinderWeighted_mixed_radial_ordered hα hα1 hc hd ha hδ hδ1 f hts'
      (by simpa only [abs_of_neg (sub_neg.mpr hts'),neg_sub] using hts) x
    rw [hx,abs_sub_comm] at h
    have he : Real.exp (δ*t)≤Real.exp (δ*s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts'.le hδ)
    apply (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans
    simpa only [abs_of_neg (sub_neg.mpr hts'),neg_sub] using h
end
end Steklov.Realization.Analytic
