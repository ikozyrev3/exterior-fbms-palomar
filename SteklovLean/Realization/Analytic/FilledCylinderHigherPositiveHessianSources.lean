module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherHessianSources
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatAngularHessian
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrectionAngularHolder
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrectionHessian
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatMixedHessianSource

@[expose] public section

/-! Actual positive-c closed-end Hessians of the original higher field,
constructed from the exact flat and Poisson decomposition. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_8f135e90_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

def filledCylinderHigherRadialHessianSource_positive : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)+
      filledCylinderFlatCorrectionRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f

def filledCylinderHigherAngularHessianSource_positive : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderFlatAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)+
      filledCylinderFlatCorrectionAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f

def filledCylinderHigherMixedHessianSource_positive : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderFlatMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)+
      filledCylinderFlatCorrectionMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f


end

end Steklov.Realization.Analytic
