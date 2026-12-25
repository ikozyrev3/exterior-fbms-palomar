module

public import SteklovLean.Realization.Analytic.NeckClosedRadialFTC
public import SteklovLean.Realization.Analytic.NeckHigherClosedMixedHolder

@[expose] public section

/-! Actual radial integral identities on the entire closed cylinder for the original higher height. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_3d7ae94c_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def higherClosedRadialFirstField {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) : C(AngularCylinder S,ℝ) :=
  ⟨higherAngularRadialDerivativeSum (show 0 ≤ S by linarith) q,
    continuous_higherAngularRadialDerivativeSum hS hα0 q⟩

def higherClosedAngularFirstField {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α) : C(AngularCylinder S,ℝ) :=
  ⟨higherAngularTangentialDerivativeSum (show 0 ≤ S by linarith) q,
    continuous_higherAngularTangentialDerivativeSum (show 0 < S by linarith) hα0 q⟩

theorem higherHeight_closed_radial_integral {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (q : AngularSource S α)
    (θ : AddCircle (2*Real.pi)) (s t : Icc (-S) S) :
    higherAngularSum (show 0 ≤ S by linarith) q (t,θ)-higherAngularSum (show 0 ≤ S by linarith) q (s,θ) =
      ∫ r in s.val..t.val, higherClosedRadialFirstField hS hα0 q (projIcc (-S) S (by linarith) r,θ) := by
  apply closedCylinder_radial_integral_of_interior (show 0 ≤ S by linarith)
    (higherAngularHeightMap (show 0 < S by linarith) q) (higherClosedRadialFirstField hS hα0 q) _ θ s t
  intro φ r hr
  obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective φ
  have hd := hasDerivAt_higherInteriorHeightLift_radial hS hα0 q (r,φ) ⟨hr,mem_univ _⟩
  simpa only [higherInteriorHeightLift,continuedHigherAngularHeight,extendNeckSource,Function.comp_apply,
    higherInteriorRadialLift,continuedHigherRadialDerivativeCircle,projIcc_of_mem _ ⟨hr.1.le,hr.2.le⟩]
    using! hd

theorem higherRadialFirst_closed_radial_integral {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    (θ : AddCircle (2*Real.pi)) (s t : Icc (-S) S) :
    higherClosedRadialFirstField hS hα0 q (t,θ)-higherClosedRadialFirstField hS hα0 q (s,θ) =
      ∫ r in s.val..t.val, values (higherClosedRadialHessianSource hS hα0 hα1 q)
        (projIcc (-S) S (by linarith) r,θ) := by
  apply closedCylinder_radial_integral_of_interior (show 0 ≤ S by linarith)
    (higherClosedRadialFirstField hS hα0 q)
    ⟨values (higherClosedRadialHessianSource hS hα0 hα1 q),(values _).continuous⟩ _ θ s t
  intro φ r hr
  obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective φ
  change HasDerivAt _ (values (higherClosedRadialHessianSource hS hα0 hα1 q) (⟨r,hr.1.le,hr.2.le⟩,(φ : AddCircle (2*Real.pi)))) r
  rw [higherClosedRadialHessianSource_value_interior hS hα0 hα1 q _ hr]
  exact hasDerivAt_higherInteriorRadialLift_radial hS hα0 hα1.le q (r,φ) ⟨hr,mem_univ _⟩

theorem higherAngularFirst_closed_radial_integral {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α)
    (θ : AddCircle (2*Real.pi)) (s t : Icc (-S) S) :
    higherClosedAngularFirstField hS hα0 q (t,θ)-higherClosedAngularFirstField hS hα0 q (s,θ) =
      ∫ r in s.val..t.val, values (higherClosedMixedHessianSource hS hα0 hα1 q)
        (projIcc (-S) S (by linarith) r,θ) := by
  apply closedCylinder_radial_integral_of_interior (show 0 ≤ S by linarith)
    (higherClosedAngularFirstField hS hα0 q)
    ⟨values (higherClosedMixedHessianSource hS hα0 hα1 q),(values _).continuous⟩ _ θ s t
  intro φ r hr
  obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective φ
  change HasDerivAt _ (values (higherClosedMixedHessianSource hS hα0 hα1 q) (⟨r,hr.1.le,hr.2.le⟩,(φ : AddCircle (2*Real.pi)))) r
  rw [higherClosedMixedHessianSource_value_interior hS hα0 hα1 q _ hr]
  exact hasDerivAt_higherInteriorAngularLift_radial hS hα0 hα1.le q (r,φ) ⟨hr,mem_univ _⟩

end Steklov.Realization.Analytic.Neck
