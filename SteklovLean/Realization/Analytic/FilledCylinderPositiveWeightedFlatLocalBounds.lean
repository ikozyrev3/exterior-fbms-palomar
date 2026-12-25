module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedFlatSource
public import SteklovLean.Realization.Analytic.FrozenExponentialHolder

@[expose] public section

/-! Actual weighted flat Poisson estimates for every c>0 with d=1-2*c^2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem filledCylinderHigherFlatGlobalSource_eq_frozen_positive (p : GlobalAngularCylinder) :
    values (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      frozenDecayValues a δ (filledCylinderHigherWeightedFlatGlobalSource_positive hα hα1 hc hcritical hδ hδ1 f) p :=
  filledCylinderHigherFlatGlobalSource_frozen_factor_positive hα hα1 hc hcritical ha hδ hδ1 f p


end
end Steklov.Realization.Analytic
