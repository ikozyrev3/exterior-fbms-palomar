module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveClosedRadialHessian

@[expose] public section

/-! Actual positive-c closed-end Hessians of the original higher field,
constructed from the exact flat and Poisson decomposition. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_a37866ba_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderHigherClosedAngularField_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (θ : AddCircle (2*Real.pi)) (t : ℝ) : ℝ :=
  wholeCylinderFlatAngularCircle hα
    (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f)
    (fun s => filledCylinderHigherFlatGlobalSource_moment_low_positive hα hα1.le hc hcritical ha hδ hδ1 f false 0 (by omega) s) t θ+
      logarithmicPoissonValue (filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f).val.2.1 (t-a) θ

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α)
include hw hcritical

theorem hasDerivAt_angular_filledCylinderHigherPhysicalContinuation_positive {t : ℝ} (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t)
      (filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1 f (x : AddCircle (2*Real.pi)) t) x := by
  let Q := filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f
  let hq := fun s => filledCylinderHigherFlatGlobalSource_moment_low_positive hα hα1.le hc hcritical ha hδ hδ1 f false 0 (by omega) s
  let J := filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f
  let τ : Ici (0 : ℝ) := ⟨t-a,sub_nonneg.mpr ht⟩
  have he : (fun y : ℝ => filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t)=
      fun y : ℝ => wholeCylinderFlatCircle Q false t (y : AddCircle (2*Real.pi))+
        halfCylinderPoisson J.val.1 (τ,(y : AddCircle (2*Real.pi))) := by
    funext y
    rw [filledCylinderHigherPhysicalContinuation_flat_decomposition_positive hα hα1 hc hcritical ha hδ hδ1 f ht,
      filledCylinderFlatCorrectionContinuation_eq_logPoisson_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht]
    rfl
  rw [he]
  exact (hasDerivAt_angular_wholeCylinderFlatCircle hα Q hq t x).add (halfCylinderPoisson_jet_first J τ x)

theorem angular_deriv_filledCylinderHigherPhysicalContinuation_positive {t : ℝ} (ht : a≤t) (x : ℝ) :
    deriv (fun y : ℝ => filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t) x=
      filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1 f (x : AddCircle (2*Real.pi)) t :=
  (hasDerivAt_angular_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht x).deriv


theorem filledCylinderHigherMixedHessianSource_fields_positive {t : ℝ} (ht : a≤t) (x : ℝ) :
    values (filledCylinderHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
      ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))=
      globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f)
        t (x : AddCircle (2*Real.pi))+
      halfCylinderPoissonJetMixed hα (filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f)
        ((⟨t-a,sub_nonneg.mpr ht⟩ : Ici (0 : ℝ)),(x : AddCircle (2*Real.pi))) := by
  change values (wholeCylinderFlatMixedSource hα hα1 _) (t,(x : AddCircle (2*Real.pi)))+
    values (poissonMixedJointHolderCLM hα hα1 _) _=_
  rw [wholeCylinderFlatMixedSource_values,poissonMixedJointHolderCLM_values]
  rfl


end

end Steklov.Realization.Analytic
