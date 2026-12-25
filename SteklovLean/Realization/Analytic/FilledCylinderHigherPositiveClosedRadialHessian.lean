module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherClosedRadialHessian
public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveHessianSources
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrectionRadial

@[expose] public section

/-! Actual positive-c closed-end Hessians of the original higher field,
constructed from the exact flat and Poisson decomposition. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_bc870f48_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderHigherClosedRadialField_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (θ : AddCircle (2*Real.pi)) (t : ℝ) : ℝ :=
  wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f) true t θ+
    poissonJetRadialPrimitive (filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f) (t-a) θ

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hw : zeroField a=c)
    (f : FilledCylinderSource a α)

theorem filledCylinderHigherPhysicalContinuation_flat_decomposition_positive {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    filledCylinderHigherPhysicalContinuation hα c d δ f θ t=
      wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f) false t θ+
        filledCylinderFlatCorrectionContinuation_positive hα hα1 hc hcritical ha hδ hδ1 f θ t := by
  have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
  unfold filledCylinderHigherPhysicalContinuation filledCylinderWeightedContinuation filledCylinderFlatCorrectionContinuation_positive
  rw [hr]
  have he := filledCylinderHigher_flat_reconstruction_positive hα hα1.le hc hcritical ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ)
  rw [filledCylinderFlatParticularSum_eq_wholeCircle_positive] at he
  exact he

include hw hcritical

theorem hasDerivWithinAt_filledCylinderHigherPhysicalContinuation_positive {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (filledCylinderHigherPhysicalContinuation hα c d δ f θ)
      (filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1 f θ t) (Ici a) t := by
  let Q := filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ θ
  have hp := (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_wholeCylinderFlatCircle hα Q t)).hasDerivWithinAt (s := Ici a)
  have hcor := hasDerivWithinAt_filledCylinderFlatCorrectionContinuation_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht θ
  apply (hp.add hcor).congr
  · intro x hx
    exact filledCylinderHigherPhysicalContinuation_flat_decomposition_positive hα hα1 hc hcritical ha hδ hδ1 f hx θ
  · exact filledCylinderHigherPhysicalContinuation_flat_decomposition_positive hα hα1 hc hcritical ha hδ hδ1 f ht θ

theorem derivWithin_filledCylinderHigherPhysicalContinuation_positive {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    derivWithin (filledCylinderHigherPhysicalContinuation hα c d δ f θ) (Ici a) t=
      filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1 f θ t :=
  (hasDerivWithinAt_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht θ).derivWithin
    (uniqueDiffOn_Ici a t ht)

theorem hasDerivWithinAt_derivWithin_filledCylinderHigherPhysicalContinuation_positive {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun x => derivWithin
      (filledCylinderHigherPhysicalContinuation hα c d δ f θ) (Ici a) x)
      (values (filledCylinderHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
  let Q := filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f
  let J := filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f
  let L : C(AddCircle (2*Real.pi),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ θ
  have hp := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_wholeCylinderFlatCircleFirst hα Q t)
  have hcor := hasDerivAt_shiftedPoissonRadialPrimitive J a t θ
  have hv : poissonJetSecondCurve J (t-a) θ=
      halfCylinderPoissonJetSecondRadial J ((⟨t-a,sub_nonneg.mpr ht⟩ : Ici (0 : ℝ)),θ) := by
    change halfCylinderPoissonJetSecondRadial J
      (⟨max (t-a) 0,by change 0≤max (t-a) 0; exact le_max_right _ _⟩,θ)=_
    simp only [max_eq_left (sub_nonneg.mpr ht)]
  rw [hv] at hcor
  have h := (hp.add hcor).hasDerivWithinAt (s := Ici a)
  have hsource : values (filledCylinderHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)=
      globalSymmetricPoissonDefect Q t θ+
        halfCylinderPoissonJetSecondRadial J ((⟨t-a,sub_nonneg.mpr ht⟩ : Ici (0 : ℝ)),θ) := by
    change values (filledCylinderFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) (t,θ)+
      values (poissonSecondRadialJointHolderCLM hα1 J) _=_
    rw [filledCylinderFlatRadialHessianSource_values_positive,poissonSecondRadialJointHolderCLM_values]
    rfl
  rw [hsource]
  apply h.congr
  · intro x hx
    exact derivWithin_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1 hw f hx θ
  · exact derivWithin_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht θ


end

end Steklov.Realization.Analytic
