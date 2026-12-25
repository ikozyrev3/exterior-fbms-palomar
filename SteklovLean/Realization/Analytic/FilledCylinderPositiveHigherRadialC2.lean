module

public import SteklovLean.Realization.Analytic.FilledCylinderC1
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatRadialHessian

@[expose] public section

/-! Genuine candidate regularity and equations for every c>0. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_e245d67f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderHigherLift_flat_decomposition_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (t : Ici a) (θ : ℝ) :
    Real.exp (-δ*t.val)*filledCylinderLift hα c d δ f (t.val,θ)=
      wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) false t.val
        (θ : AddCircle (2*Real.pi))+
      filledCylinderFlatCorrectionLift_positive hα hα1 hc hcritical ha hδ hδ1 f (t.val,θ) := by
  rw [filledCylinderLift_on_cylinder hα f t θ,
    filledCylinderHigher_flat_reconstruction_positive hα hα1 hc hcritical ha hδ hδ1 f (t,(θ : AddCircle (2*Real.pi))),
    filledCylinderFlatParticularSum_eq_wholeCircle_positive,
    filledCylinderFlatCorrectionLift_on_end_positive]


end Steklov.Realization.Analytic
