module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedFlatSource
public import SteklovLean.Realization.Analytic.FrozenExponentialHolder

@[expose] public section

/-! Actual weighted local and tempered Holder bounds for the old flat
whole-cylinder source, with no loss of exponent and original-source constants. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem filledCylinderHigherFlatGlobalSource_eq_frozen (p : GlobalAngularCylinder) :
    values (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) p=
      frozenDecayValues a δ (filledCylinderHigherWeightedFlatGlobalSource hα hα1 hc hd hδ hδ1 f) p :=
  filledCylinderHigherFlatGlobalSource_frozen_factor hα hα1 hc hd ha hδ hδ1 f p


end
end Steklov.Realization.Analytic
