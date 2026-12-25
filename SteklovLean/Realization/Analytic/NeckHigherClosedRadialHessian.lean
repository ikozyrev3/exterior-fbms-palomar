module

public import SteklovLean.Realization.Analytic.NeckHigherClosedBoundaryCorrection
public import SteklovLean.Realization.Analytic.NeckInteriorStripContinuity

@[expose] public section

/-! A genuine uniformly bounded closed Holder representative of the original radial Hessian. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_6e4f27a9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckGlobalInclusionMap (S : ℝ) : C(AngularCylinder S,GlobalAngularCylinder) :=
  ⟨fun p => (p.1.val,p.2),continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd⟩

theorem neckGlobalInclusionMap_isometry (S : ℝ) : Isometry (neckGlobalInclusionMap S) :=
  Isometry.of_dist_eq (fun _ _ => rfl)

def higherClosedRadialHessianSource {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) : AngularSource S α :=
  nonexpandingSourcePullback (neckGlobalInclusionMap S) (neckGlobalInclusionMap_isometry S).lipschitzWith
    (higherSymmetricRadialHolderSource hS hα0 hα1 q)-higherClosedBoundaryCorrectionSource hS hα0 hα1 q

theorem norm_higherClosedRadialHessianSource_le {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) :
    ‖higherClosedRadialHessianSource hS hα0 hα1 q‖ ≤
      ((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+
        4*poissonJointHolderConstant α*(max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1))*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖ := by
  have h0 := (norm_nonexpandingSourcePullback_le (neckGlobalInclusionMap S) (neckGlobalInclusionMap_isometry S).lipschitzWith
    (higherSymmetricRadialHolderSource hS hα0 hα1 q)).trans (norm_higherSymmetricRadialHolderSource_le hS hα0 hα1 q)
  have h1 := norm_higherClosedBoundaryCorrectionSource_le hS hα0 hα1 q
  unfold higherClosedRadialHessianSource
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α)))*‖q‖+
      ((4*poissonJointHolderConstant α)*((max (globalPoissonDefectBound α) (globalPoissonJointHolderConstant α)+1)*
        (14+8*max (2*higherAngularC0Constant) (2*higherAngularRadialC1Constant α))))*‖q‖ := add_le_add h0 h1
    _ = _ := by ring

theorem higherClosedRadialHessianSource_value_interior {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : AngularSource S α) (p : AngularCylinder S)
    (hp : p.1.val ∈ Ioo (-S) S) :
    values (higherClosedRadialHessianSource hS hα0 hα1 q) p =
      globalFlatInteriorRadialContribution S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) p.1.val p.2 := by
  obtain ⟨δ,hδ,_hδS,ht⟩ := exists_neck_interior_margin (show 0 < S by linarith) hp
  have hs : p.1.val ∈ Icc (-S+δ) (S-δ) := ⟨ht.1.le,ht.2.le⟩
  have hb := congrArg (fun F : C(AddCircle (2*Real.pi),ℝ) => F p.2)
    (higherClosedBoundaryCorrectionSource_eq_interior_series hS hδ hα0 hα1 q p.1 hs)
  change values (higherClosedBoundaryCorrectionSource hS hα0 hα1 q) p =
    globalFlatBoundaryHessianCircle S (higherInteriorGlobalFlatSource hS hα0 hα1.le q) p.1.val p.2 at hb
  change values (higherSymmetricRadialHolderSource hS hα0 hα1 q) (p.1.val,p.2)-
    values (higherClosedBoundaryCorrectionSource hS hα0 hα1 q) p = _
  rw [values_higherSymmetricRadialHolderSource,hb]
  rfl


end Steklov.Realization.Analytic.Neck
