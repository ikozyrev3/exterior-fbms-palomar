module

public import SteklovLean.Realization.Analytic.NeckClosedAngularFTC
public import SteklovLean.Realization.Analytic.NeckHigherClosedAngularHessian
public import SteklovLean.Realization.Analytic.NeckHigherClosedRadialIdentities

@[expose] public section

/-! Actual angular integral identities for all radii, including both boundary circles. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_7c323378_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem higherHeight_closed_angular_integral {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α)
    (r : Icc (-S) S) (θ : ℝ) :
    higherAngularSum (show 0 ≤ S by linarith) q (r,(θ : AddCircle (2*Real.pi)))-
      higherAngularSum (show 0 ≤ S by linarith) q (r,0) =
        circleLiftIntegralCLM θ ((higherClosedAngularFirstField hS hα0 q).curry r) := by
  apply closedCylinder_angular_integral_of_interior (show 0 < S by linarith)
    (higherAngularHeightMap (show 0 < S by linarith) q) (higherClosedAngularFirstField hS hα0 q) _ r θ
  intro s _ x
  have hd := hasDerivAt_higherInteriorHeightLift_angular hS hα0 q (s.val,x)
  simpa only [higherInteriorHeightLift,continuedHigherAngularHeight,extendNeckSource,Function.comp_apply,
    higherInteriorAngularLift,continuedHigherTangentialDerivativeCircle,projIcc_of_mem _ s.property] using! hd

theorem higherRadialFirst_closed_angular_integral {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    (r : Icc (-S) S) (θ : ℝ) :
    higherClosedRadialFirstField hS hα0 q (r,(θ : AddCircle (2*Real.pi)))-
      higherClosedRadialFirstField hS hα0 q (r,0) =
        circleLiftIntegralCLM θ ((sourceToContinuousCLM α (higherClosedMixedHessianSource hS hα0 hα1 q)).curry r) := by
  apply closedCylinder_angular_integral_of_interior (show 0 < S by linarith)
    (higherClosedRadialFirstField hS hα0 q) (sourceToContinuousCLM α (higherClosedMixedHessianSource hS hα0 hα1 q)) _ r θ
  intro s hs x
  change HasDerivAt _ (values (higherClosedMixedHessianSource hS hα0 hα1 q) (s,(x : AddCircle (2*Real.pi)))) x
  rw [higherClosedMixedHessianSource_value_interior hS hα0 hα1 q _ hs]
  have hd := hasDerivAt_higherInteriorRadialLift_angular hS hα0 hα1.le q (s.val,x) ⟨hs,mem_univ _⟩
  simpa only [higherInteriorRadialLift,continuedHigherRadialDerivativeCircle,
    projIcc_of_mem _ s.property] using! hd

theorem higherAngularFirst_closed_angular_integral {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    (r : Icc (-S) S) (θ : ℝ) :
    higherClosedAngularFirstField hS hα0 q (r,(θ : AddCircle (2*Real.pi)))-
      higherClosedAngularFirstField hS hα0 q (r,0) =
        circleLiftIntegralCLM θ ((sourceToContinuousCLM α (higherClosedAngularHessianSource hS hα0 hα1 q)).curry r) := by
  apply closedCylinder_angular_integral_of_interior (show 0 < S by linarith)
    (higherClosedAngularFirstField hS hα0 q) (sourceToContinuousCLM α (higherClosedAngularHessianSource hS hα0 hα1 q)) _ r θ
  intro s hs x
  change HasDerivAt _ (values (higherClosedAngularHessianSource hS hα0 hα1 q) (s,(x : AddCircle (2*Real.pi)))) x
  rw [higherClosedAngularHessianSource_value_interior hS hα0 hα1 q _ hs]
  have hd := hasDerivAt_higherInteriorAngularLift_angular hS hα0 hα1.le q (s.val,x) ⟨hs,mem_univ _⟩
  simpa only [higherInteriorAngularLift,continuedHigherTangentialDerivativeCircle,
    projIcc_of_mem _ s.property] using! hd

end Steklov.Realization.Analytic.Neck
