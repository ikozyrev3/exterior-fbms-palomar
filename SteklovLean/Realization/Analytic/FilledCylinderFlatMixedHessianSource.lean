module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import SteklovLean.Realization.Analytic.FilledCylinderHigherFlatSource
public import SteklovLean.Realization.Analytic.WholeCylinderFlatMixedSource

@[expose] public section

/-! Genuine joint same-exponent Holder source of the actual mixed
Hessian of the concrete particular solution, including the closed end. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3500ca59_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledCylinderFlatMixedHessianSource {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    Source GlobalAngularCylinder α :=
  wholeCylinderFlatMixedSource hα hα1
    (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f)


end Steklov.Realization.Analytic
