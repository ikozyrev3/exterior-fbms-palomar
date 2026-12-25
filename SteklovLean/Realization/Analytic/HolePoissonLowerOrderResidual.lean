module

public import SteklovLean.Realization.Analytic.Holder.SourceProduct
public import SteklovLean.Realization.Analytic.HolePoissonCutoffResidual

@[expose] public section

/-! Explicit first-order and potential terms for the polar exterior seed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder MeasureTheory Set
local instance localInstance_1b7b7293_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holePoissonLowerOrderSource {R r : ℝ} (hR : 0<R) (hr : R≤r)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (f : CircleC2Jet α)
    (br bθ V : Source (AddCircle (2*Real.pi)) α) : Source (AddCircle (2*Real.pi)) α :=
  sourceProduct br (holeExteriorPoissonRadialSource hR hr hα hα1 f)+
    (1/r) • sourceProduct bθ (holeExteriorPoissonAngularSource hR hr hα1.le f)+
    sourceProduct V (holePoissonValueSource hR hr hα1.le f)


end Steklov.Realization.Analytic
