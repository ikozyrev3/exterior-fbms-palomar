module

public import SteklovLean.Realization.Analytic.NeckClosedFirstHolder
public import SteklovLean.Realization.Analytic.NeckHigherClosedAngularIdentities
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJetCompatibility

@[expose] public section

/-! Genuine closed Holder Sources of the original first derivatives, from actual integral identities. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def higherClosedRadialFirstSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : AngularSource S α :=
  closedCylinderHolderSourceOfIntegrals (show 0 ≤ S by linarith) hα1.le
    (higherClosedRadialFirstField hS hα0 q)
    (sourceToContinuousCLM α (higherClosedRadialHessianSource hS hα0 hα1 q))
    (sourceToContinuousCLM α (higherClosedMixedHessianSource hS hα0 hα1 q))
    (higherRadialFirst_closed_radial_integral hS hα0 hα1 q)
    (higherRadialFirst_closed_angular_integral hS hα0 hα1 q)

def higherClosedAngularFirstSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : AngularSource S α :=
  closedCylinderHolderSourceOfIntegrals (show 0 ≤ S by linarith) hα1.le
    (higherClosedAngularFirstField hS hα0 q)
    (sourceToContinuousCLM α (higherClosedMixedHessianSource hS hα0 hα1 q))
    (sourceToContinuousCLM α (higherClosedAngularHessianSource hS hα0 hα1 q))
    (higherAngularFirst_closed_radial_integral hS hα0 hα1 q)
    (higherAngularFirst_closed_angular_integral hS hα0 hα1 q)


theorem norm_neckSourceToContinuous_le {S : ℝ} {α : ℝ≥0} (f : AngularSource S α) :
    ‖sourceToContinuousCLM α f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro p
  exact abs_values_le_norm f p

theorem norm_higherClosedRadialFirstField_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) :
    ‖higherClosedRadialFirstField hS hα0 q‖ ≤ higherAngularRadialC1Constant α*‖q‖ := by
  apply (ContinuousMap.norm_le _ (by positivity [higherAngularRadialC1Constant_nonneg α])).mpr
  intro p
  exact higherAngularRadialDerivativeSum_bound hS hα0 q p

theorem norm_higherClosedAngularFirstField_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) :
    ‖higherClosedAngularFirstField hS hα0 q‖ ≤ higherAngularRadialC1Constant α*‖q‖ := by
  apply (ContinuousMap.norm_le _ (by positivity [higherAngularRadialC1Constant_nonneg α])).mpr
  intro p
  exact higherAngularTangentialDerivativeSum_uniform_bound (show 0 < S by linarith) hα0 q p

theorem norm_higherClosedRadialFirstSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherClosedRadialFirstSource hS hα0 hα1 q‖ ≤
      max (2*higherAngularRadialC1Constant α*‖q‖)
        (‖higherClosedRadialHessianSource hS hα0 hα1 q‖+‖higherClosedMixedHessianSource hS hα0 hα1 q‖) := by
  apply (norm_closedCylinderHolderSourceOfIntegrals_le (show 0 ≤ S by linarith) hα1.le _ _ _ _ _).trans
  exact max_le_max (by nlinarith [norm_higherClosedRadialFirstField_le hS hα0 q])
    (add_le_add (norm_neckSourceToContinuous_le _) (norm_neckSourceToContinuous_le _))

theorem norm_higherClosedAngularFirstSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherClosedAngularFirstSource hS hα0 hα1 q‖ ≤
      max (2*higherAngularRadialC1Constant α*‖q‖)
        (‖higherClosedMixedHessianSource hS hα0 hα1 q‖+‖higherClosedAngularHessianSource hS hα0 hα1 q‖) := by
  apply (norm_closedCylinderHolderSourceOfIntegrals_le (show 0 ≤ S by linarith) hα1.le _ _ _ _ _).trans
  exact max_le_max (by nlinarith [norm_higherClosedAngularFirstField_le hS hα0 q])
    (add_le_add (norm_neckSourceToContinuous_le _) (norm_neckSourceToContinuous_le _))

end Steklov.Realization.Analytic.Neck
