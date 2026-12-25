module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherClosedRadialHessian

@[expose] public section

/-! Genuine angular and both mixed derivatives of the original higher
solution on the closed end, with the actual assembled Holder fields. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_94c88805_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderHigherClosedAngularField {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (θ : AddCircle (2*Real.pi)) (t : ℝ) : ℝ :=
  wholeCylinderFlatAngularCircle hα
    (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f)
    (fun s => filledCylinderHigherFlatGlobalSource_moment_low hα hα1.le hc hd ha hδ hδ1 f false 0 (by omega) s) t θ+
      logarithmicPoissonValue (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f).val.2.1 (t-a) θ

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    (f : FilledCylinderSource a α)
include hw hcritical

theorem hasDerivAt_angular_filledCylinderHigherPhysicalContinuation {t : ℝ} (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t)
      (filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1 f (x : AddCircle (2*Real.pi)) t) x := by
  let Q := filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f
  let hq := fun s => filledCylinderHigherFlatGlobalSource_moment_low hα hα1.le hc hd ha hδ hδ1 f false 0 (by omega) s
  let J := filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f
  let τ : Ici (0 : ℝ) := ⟨t-a,sub_nonneg.mpr ht⟩
  have he : (fun y : ℝ => filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t)=
      fun y : ℝ => wholeCylinderFlatCircle Q false t (y : AddCircle (2*Real.pi))+
        halfCylinderPoisson J.val.1 (τ,(y : AddCircle (2*Real.pi))) := by
    funext y
    rw [filledCylinderHigherPhysicalContinuation_flat_decomposition hα hα1 hc hd ha hδ hδ1 f ht,
      filledCylinderFlatCorrectionContinuation_eq_logPoisson hα hα1 hc hd ha hδ hδ1 hw hcritical f ht]
    rfl
  rw [he]
  exact (hasDerivAt_angular_wholeCylinderFlatCircle hα Q hq t x).add (halfCylinderPoisson_jet_first J τ x)

theorem angular_deriv_filledCylinderHigherPhysicalContinuation {t : ℝ} (ht : a≤t) (x : ℝ) :
    deriv (fun y : ℝ => filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t) x=
      filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1 f (x : AddCircle (2*Real.pi)) t :=
  (hasDerivAt_angular_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1 hw hcritical f ht x).deriv


theorem filledCylinderHigherMixedHessianSource_fields {t : ℝ} (ht : a≤t) (x : ℝ) :
    values (filledCylinderHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f)
      ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))=
      globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f)
        t (x : AddCircle (2*Real.pi))+
      halfCylinderPoissonJetMixed hα (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)
        ((⟨t-a,sub_nonneg.mpr ht⟩ : Ici (0 : ℝ)),(x : AddCircle (2*Real.pi))) := by
  change values (wholeCylinderFlatMixedSource hα hα1 _) (t,(x : AddCircle (2*Real.pi)))+
    values (poissonMixedJointHolderCLM hα hα1 _) _=_
  rw [wholeCylinderFlatMixedSource_values,poissonMixedJointHolderCLM_values]
  rfl


end
end Steklov.Realization.Analytic
