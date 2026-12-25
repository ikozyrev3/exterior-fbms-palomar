module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveClosedAngularHessian

@[expose] public section

/-! Actual complete weighted higher regularity for every c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_ba5bb406_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)
include hα1 hc hcritical ha hδ hδ1

theorem filledCylinderHigherPhysicalContinuation_weighted_bound_positive {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|filledCylinderHigherPhysicalContinuation hα c d δ f θ t|≤
      filledCylinderHigherHolderConstant α*‖f‖ := by
  have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
  have h := (abs_values_le_norm (filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f)
    ((⟨t,ht⟩ : Ici a),θ)).trans (norm_filledCylinderHigherWeightedSource_le_positive hα hα1.le hc hcritical hδ hδ1.le f)
  unfold filledCylinderHigherPhysicalContinuation filledCylinderWeightedContinuation
  rw [hr,abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add,
    show δ*t+-δ*t=0 by ring,Real.exp_zero,one_mul]
  exact h

theorem hasDerivAt_angular_filledCylinderHigherClosedAngularField_positive {t : ℝ} (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1.le f
      (y : AddCircle (2*Real.pi)) t)
      (values (filledCylinderHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f)
        ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
  let Q := filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f
  let hq := fun s => filledCylinderHigherFlatGlobalSource_moment_low_positive hα hα1.le hc hcritical ha hδ hδ1.le f false 0 (by omega) s
  let J := filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1.le f
  let τ : Ici (0 : ℝ) := ⟨t-a,sub_nonneg.mpr ht⟩
  have hv : values (filledCylinderHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f)
      ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))=
      wholeCylinderFlatAngularHessian Q t (x : AddCircle (2*Real.pi))+
        halfCylinderPoisson (sourceToContinuousCLM α J.val.2.2) (τ,(x : AddCircle (2*Real.pi))) := by
    change (values Q (t,(x : AddCircle (2*Real.pi)))-
      values (filledCylinderFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) (t,(x : AddCircle (2*Real.pi))))+_=_
    rw [filledCylinderFlatRadialHessianSource_values_positive]
    rfl
  rw [hv]
  change HasDerivAt (fun y : ℝ => wholeCylinderFlatAngularCircle hα Q hq t (y : AddCircle (2*Real.pi))+
    halfCylinderPoisson J.val.2.1 (τ,(y : AddCircle (2*Real.pi)))) _ x
  simpa only [Pi.add_apply] using! (hasDerivAt_angular_wholeCylinderFlatAngularCircle hα Q hq t x).add
    (halfCylinderPoisson_jet_second J τ x)

end
end Steklov.Realization.Analytic
