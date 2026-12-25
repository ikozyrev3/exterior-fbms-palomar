module

public import SteklovLean.Realization.Analytic.Holder.RectangleDerivativeEstimate
public import SteklovLean.Realization.Analytic.NeckGlobalMixedAngularHolder
public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricDefectHolderSource
public import SteklovLean.Realization.Analytic.WholeCylinderFlatMixedDerivative

@[expose] public section

/-! Joint same-exponent Holder control of the genuine whole-line mixed
Hessian, obtained by actual finite differences of the first radial field. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_79dee9ea_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def wholeCylinderMixedRadialHolderConstant (α : ℝ≥0) : ℝ :=
  2*globalPoissonMixedAngularHolderConstant α+
    max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)

def wholeCylinderMixedJointHolderConstant (α : ℝ≥0) : ℝ :=
  wholeCylinderMixedRadialHolderConstant α+globalPoissonMixedAngularHolderConstant α

theorem wholeCylinderMixedRadialHolderConstant_nonneg {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    0≤wholeCylinderMixedRadialHolderConstant α :=
  add_nonneg (mul_nonneg (by norm_num) (globalPoissonMixedAngularHolderConstant_nonneg hα hα1))
    ((globalPoissonDefectBound_nonneg α).trans (le_max_left _ _))

theorem abs_wholeCylinderMixed_radial_sub_holder_of_lt {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (q : Source GlobalAngularCylinder α)
    {s t : ℝ} (hst : s<t) (θ : ℝ) :
    |globalPoissonMixedDefectBochner q t (θ : AddCircle (2*Real.pi))-
      globalPoissonMixedDefectBochner q s (θ : AddCircle (2*Real.pi))| ≤
      wholeCylinderMixedRadialHolderConstant α*‖q‖*(t-s)^(α : ℝ) := by
  have hA := globalPoissonMixedAngularHolderConstant_nonneg hα hα1
  have hS : 0≤max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α) :=
    (globalPoissonDefectBound_nonneg α).trans (le_max_left _ _)
  have hh : 0<t-s := sub_pos.mpr hst
  have hdist (x y : ℝ) : dist (x : AddCircle (2*Real.pi)) (y : AddCircle (2*Real.pi))≤|x-y| := by
    rw [dist_eq_norm,← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  have hb := abs_mixed_radial_sub_le
    (R := fun r x => wholeCylinderFlatCircle q true r (x : AddCircle (2*Real.pi)))
    (RR := fun r x => globalSymmetricPoissonDefect q r (x : AddCircle (2*Real.pi)))
    (M := fun r x => globalPoissonMixedDefectBochner q r (x : AddCircle (2*Real.pi))) hst
    (fun r _ x _ => hasDerivAt_angular_wholeCylinderFlatCircleFirst hα q r x)
    (by
      intro r _ x
      let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (x : AddCircle (2*Real.pi))
      simpa only [Function.comp_def] using! L.hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_wholeCylinderFlatCircleFirst hα q r))
    (B := globalPoissonMixedAngularHolderConstant α*‖q‖*(t-s)^(α : ℝ))
    (A := max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*‖q‖*(t-s)^(α : ℝ))
    (by
      intro r _ x hx
      rw [globalPoissonMixedDefectBochner_value hα,globalPoissonMixedDefectBochner_value hα]
      have h := abs_globalPoissonMixedDefectIntegral_angle_sub_real_holder_le hα hα1 q r x θ
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (norm_nonneg q))
      apply Real.rpow_le_rpow (abs_nonneg _) _ α.property
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2])
    (by
      intro r _
      have h := abs_globalSymmetricPoissonDefect_joint_sub_holder_le hα hα1 q
        (r,((θ+(t-s) : ℝ) : AddCircle (2*Real.pi))) (r,(θ : AddCircle (2*Real.pi)))
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hS (norm_nonneg q))
      apply Real.rpow_le_rpow dist_nonneg _ α.property
      simp only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg)]
      exact (hdist (θ+(t-s)) θ).trans (by rw [add_sub_cancel_left,abs_of_pos hh]))
  exact hb.trans_eq (by unfold wholeCylinderMixedRadialHolderConstant; ring)

theorem abs_wholeCylinderMixed_radial_sub_holder {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (q : Source GlobalAngularCylinder α)
    (s t : ℝ) (θ : AddCircle (2*Real.pi)) :
    |globalPoissonMixedDefectBochner q t θ-globalPoissonMixedDefectBochner q s θ| ≤
      wholeCylinderMixedRadialHolderConstant α*‖q‖*|t-s|^(α : ℝ) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rcases lt_trichotomy s t with h|h|h
  · simpa only [abs_of_pos (sub_pos.mpr h)] using abs_wholeCylinderMixed_radial_sub_holder_of_lt hα hα1 q h x
  · subst t
    simp only [sub_self,abs_zero,Real.zero_rpow (ne_of_gt hα),mul_zero,le_refl]
  · have hb := abs_wholeCylinderMixed_radial_sub_holder_of_lt hα hα1 q h x
    rw [abs_sub_comm] at hb
    simpa only [abs_of_neg (sub_neg.mpr h),neg_sub] using hb

theorem abs_wholeCylinderMixed_joint_sub_holder {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (q : Source GlobalAngularCylinder α)
    (p z : GlobalAngularCylinder) :
    |globalPoissonMixedDefectBochner q p.1 p.2-globalPoissonMixedDefectBochner q z.1 z.2| ≤
      wholeCylinderMixedJointHolderConstant α*‖q‖*(dist p z)^(α : ℝ) := by
  have hr := abs_wholeCylinderMixed_radial_sub_holder hα hα1 q z.1 p.1 p.2
  have ha := abs_globalPoissonMixedDefectIntegral_angle_sub_holder_le hα hα1 q z.1 p.2 z.2
  rw [← globalPoissonMixedDefectBochner_value hα,← globalPoissonMixedDefectBochner_value hα] at ha
  have hdR : |p.1-z.1|≤dist p z := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hdA : dist p.2 z.2≤dist p z := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hr' := hr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hdR α.property)
    (mul_nonneg (wholeCylinderMixedRadialHolderConstant_nonneg hα hα1) (norm_nonneg q)))
  have ha' := ha.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hdA α.property)
    (mul_nonneg (globalPoissonMixedAngularHolderConstant_nonneg hα hα1) (norm_nonneg q)))
  have he : globalPoissonMixedDefectBochner q p.1 p.2-globalPoissonMixedDefectBochner q z.1 z.2=
      (globalPoissonMixedDefectBochner q p.1 p.2-globalPoissonMixedDefectBochner q z.1 p.2)+
      (globalPoissonMixedDefectBochner q z.1 p.2-globalPoissonMixedDefectBochner q z.1 z.2) := by ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hr' ha').trans_eq (by unfold wholeCylinderMixedJointHolderConstant; ring))

end Steklov.Realization.Analytic
