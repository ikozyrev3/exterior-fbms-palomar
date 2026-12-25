module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveFlatSource
public import SteklovLean.Realization.Analytic.WholeCylinderFlatMixedSource

@[expose] public section

/-! Actual positive-c closed-end Hessians of the original higher field,
constructed from the exact flat and Poisson decomposition. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_e81e186c_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatMixedHessianSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    Source GlobalAngularCylinder α :=
  wholeCylinderFlatMixedSource hα hα1
    (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1 f)


end Steklov.Realization.Analytic
