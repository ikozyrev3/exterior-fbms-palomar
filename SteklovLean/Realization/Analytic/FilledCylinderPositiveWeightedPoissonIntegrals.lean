module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedPoissonDefects
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedPoissonIntegrals

@[expose] public section

/-! Actual weighted flat Poisson estimates for every c>0 with d=1-2*c^2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_abf7fe0c_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)


theorem filledCylinderWeighted_reflectedIntegral_bound_positive (t : ℝ) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialDefectIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1.le f)) (-t) θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectBound α δ := by
  exact weightedPoisson_integral_bound hα hδ1 _ t _
    (fun r hr => filledCylinderWeighted_reflectedDefect_majorant_positive hα hα1 hc hcritical ha hδ hδ1.le f t hr θ)

theorem filledCylinderWeighted_mixedIntegral_bound_positive (t : ℝ) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonMixedDefectIntegral (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) t θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectBound α δ := by
  exact weightedPoisson_integral_bound hα hδ1 _ t _
    (fun r hr => filledCylinderWeighted_mixedDefect_majorant_positive hα hα1 hc hcritical ha hδ hδ1.le f t hr θ)


theorem filledCylinderWeighted_mixedBochner_bound_positive (t : ℝ) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) t θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectBound α δ := by
  rw [globalPoissonMixedDefectBochner_value hα]
  exact filledCylinderWeighted_mixedIntegral_bound_positive hα hα1 hc hcritical ha hδ hδ1 f t θ


end
end Steklov.Realization.Analytic
