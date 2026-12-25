module

public import SteklovLean.Realization.Analytic.FilledCylinderFlatRadialHessian

@[expose] public section

/-! Actual angular Hessian of the concrete particular solution on the closed
filled end, with a genuine joint same-exponent Holder representative. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_141ef1c5_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩


def filledCylinderFlatAngularHessianSource
    {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    Source GlobalAngularCylinder α :=
  filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f-
    filledCylinderFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1 f


end Steklov.Realization.Analytic
