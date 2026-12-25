module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedPoissonDefects
public import SteklovLean.Realization.Analytic.NeckGlobalPoissonMixedBochner

@[expose] public section

/-! Weighted point bounds for the actual flat Hessian integrals. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_9b130654_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem weightedPoisson_integral_bound {α : ℝ≥0} (hα : 0<(α : ℝ))
    {δ : ℝ} (hδ1 : δ<1) (N t : ℝ) (g : ℝ→ℝ)
    (hg : ∀ r>0, Real.exp (δ*t)*|g r|≤N*weightedPoissonDefectMajorant α δ r) :
    Real.exp (δ*t)*|∫ r in Ioi (0 : ℝ), g r|≤N*weightedPoissonDefectBound α δ := by
  have hb : ∀ᵐ r ∂volume.restrict (Ioi 0),
      ‖Real.exp (δ*t)*g r‖≤N*weightedPoissonDefectMajorant α δ r := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall (fun r hr => by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using hg r hr)
  have h := norm_integral_le_of_norm_le
    ((integrableOn_weightedPoissonDefectMajorant hα hδ1).const_mul N) hb
  simpa only [integral_const_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
    weightedPoissonDefectBound] using! h

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)


theorem filledCylinderWeighted_reflectedIntegral_bound (t : ℝ) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonRadialDefectIntegral (globalReflectionSource (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1.le f)) (-t) θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectBound α δ := by
  exact weightedPoisson_integral_bound hα hδ1 _ t _
    (fun r hr => filledCylinderWeighted_reflectedDefect_majorant hα hα1 hc hd ha hδ hδ1.le f t hr θ)

theorem filledCylinderWeighted_mixedIntegral_bound (t : ℝ) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonMixedDefectIntegral (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1.le f) t θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectBound α δ := by
  exact weightedPoisson_integral_bound hα hδ1 _ t _
    (fun r hr => filledCylinderWeighted_mixedDefect_majorant hα hα1 hc hd ha hδ hδ1.le f t hr θ)


theorem filledCylinderWeighted_mixedBochner_bound (t : ℝ) (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1.le f) t θ|≤
      ((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*weightedPoissonDefectBound α δ := by
  rw [globalPoissonMixedDefectBochner_value hα]
  exact filledCylinderWeighted_mixedIntegral_bound hα hα1 hc hd ha hδ hδ1 f t θ


end
end Steklov.Realization.Analytic
