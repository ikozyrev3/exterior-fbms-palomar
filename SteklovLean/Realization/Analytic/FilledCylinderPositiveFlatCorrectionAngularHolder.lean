module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatCorrectionAngularHolder
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveFlatCorrectionBoundary

@[expose] public section

/-! Actual closed-end Poisson correction derivatives for every positive c.
The boundary jet is constructed from the original Green correction. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_1d37001a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatCorrectionAngularHessianSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a)
    (halfCylinderPoissonHolderSource hα1
      (filledCylinderFlatCorrectionBoundaryJet_positive hα hα1 hc hcritical ha hδ hδ1 f).val.2.2)


end Steklov.Realization.Analytic
