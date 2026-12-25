module

public import SteklovLean.Realization.Analytic.FilledCylinderC1
public import SteklovLean.Realization.Analytic.FilledCylinderFlatRadialHessian

@[expose] public section

/-! Actual interior radial C2 regularity of the original higher field from
its exact flat decomposition; no pointwise angular Hessian is assumed. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_7acbbeba_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderHigherLift_flat_decomposition {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (t : Ici a) (θ : ℝ) :
    Real.exp (-δ*t.val)*filledCylinderLift hα c d δ f (t.val,θ)=
      wholeCylinderFlatCircle (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) false t.val
        (θ : AddCircle (2*Real.pi))+
      filledCylinderFlatCorrectionLift hα hα1 hc hd ha hδ hδ1 f (t.val,θ) := by
  rw [filledCylinderLift_on_cylinder hα f t θ,
    filledCylinderHigher_flat_reconstruction hα hα1 hc hd ha hδ hδ1 f (t,(θ : AddCircle (2*Real.pi))),
    filledCylinderFlatParticularSum_eq_wholeCircle,
    filledCylinderFlatCorrectionLift_on_end]


end Steklov.Realization.Analytic
