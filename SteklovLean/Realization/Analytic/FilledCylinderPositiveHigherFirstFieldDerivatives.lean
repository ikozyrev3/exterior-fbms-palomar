module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveClosedAngularHessian
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonFirstJoint

@[expose] public section

/-! Actual complete weighted higher regularity for every c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_88bbaac6_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α)
include hw hcritical

theorem hasDerivWithinAt_filledCylinderHigherClosedRadialField_positive {t : ℝ} (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1.le f θ)
      (values (filledCylinderHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
  apply (hasDerivWithinAt_derivWithin_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f ht θ).congr
  · intro s hs
    exact (derivWithin_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f hs θ).symm
  · exact (derivWithin_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f ht θ).symm

theorem hasDerivAt_angular_filledCylinderHigherClosedRadialField_positive {t : ℝ} (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1.le f (y : AddCircle (2*Real.pi)) t)
      (values (filledCylinderHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
  let Q := filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f
  let J := filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1.le f
  let τ : Ici (0 : ℝ) := ⟨t-a,sub_nonneg.mpr ht⟩
  rw [filledCylinderHigherMixedHessianSource_fields_positive hα hα1 hc hcritical ha hδ hδ1.le hw f ht x]
  change HasDerivAt (fun y : ℝ => wholeCylinderFlatCircle Q true t (y : AddCircle (2*Real.pi))+
    halfCylinderPoissonJetRadial J (τ,(y : AddCircle (2*Real.pi)))) _ x
  simpa only [Pi.add_apply] using! (hasDerivAt_angular_wholeCylinderFlatCircleFirst hα Q t x).add
    (hasDerivAt_halfCylinderPoissonJetRadial_angular hα J τ x)

theorem hasDerivWithinAt_filledCylinderHigherClosedAngularField_positive {t : ℝ} (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1.le f θ)
      (values (filledCylinderHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  let Q := filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f
  let hq := fun s => filledCylinderHigherFlatGlobalSource_moment_low_positive hα hα1.le hc hcritical ha hδ hδ1.le f false 0 (by omega) s
  let J := filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1.le f
  let τ : Ici (0 : ℝ) := ⟨t-a,sub_nonneg.mpr ht⟩
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (x : AddCircle (2*Real.pi))
  have hp := (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_radial_wholeCylinderFlatAngularCircle hα Q hq t)).hasDerivWithinAt (s := Ici a)
  have hc0 := (hasDerivWithinAt_logarithmicPoissonFirst_closed hα J τ (x : AddCircle (2*Real.pi))).comp t
    ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
    (by intro s hs; change 0≤s-a; exact sub_nonneg.mpr hs)
  have hcor : HasDerivWithinAt (fun s => logarithmicPoissonValue J.val.2.1 (s-a) (x : AddCircle (2*Real.pi)))
      (halfCylinderPoissonJetMixed hα J (τ,(x : AddCircle (2*Real.pi)))) (Ici a) t := by
    simpa only [Function.comp_def,mul_one] using! hc0
  rw [filledCylinderHigherMixedHessianSource_fields_positive hα hα1 hc hcritical ha hδ hδ1.le hw f ht x]
  simpa only [filledCylinderHigherClosedAngularField_positive,Function.comp_def,Pi.add_apply] using! hp.add hcor
end
end Steklov.Realization.Analytic
