module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherHessianSources
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedMixedSource

@[expose] public section

/-! All three actual flat Hessians, exponentially conjugated, in the
complete joint Holder carrier of the closed quotient end. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_dc51e525_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

def filledCylinderWeightedFlatRadialHessianSource : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderWeightedRadialPoissonSource hα hα1 hc hd ha hδ hδ1 f)

theorem filledCylinderWeightedFlatRadialHessianSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*globalSymmetricPoissonDefect (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1.val p.2 := by
  exact filledCylinderWeightedRadialPoissonSource_values hα hα1 hc hd ha hδ hδ1 f (filledCylinderInclusion a p)

theorem norm_filledCylinderWeightedFlatRadialHessianSource_le :
    ‖filledCylinderWeightedFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤weightedRadialPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) :=
  (norm_nonexpandingSourcePullback_le _ _ _).trans
    (norm_filledCylinderWeightedRadialPoissonSource_le hα hα1 hc hd ha hδ hδ1 f)

def filledCylinderWeightedFlatMixedHessianSource : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderWeightedMixedPoissonSource hα hα1 hc hd ha hδ hδ1 f)

theorem filledCylinderWeightedFlatMixedHessianSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedFlatMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1.val p.2 := by
  exact filledCylinderWeightedMixedPoissonSource_values hα hα1 hc hd ha hδ hδ1 f (filledCylinderInclusion a p)

theorem norm_filledCylinderWeightedFlatMixedHessianSource_le :
    ‖filledCylinderWeightedFlatMixedHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤weightedMixedPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) :=
  (norm_nonexpandingSourcePullback_le _ _ _).trans
    (norm_filledCylinderWeightedMixedPoissonSource_le hα hα1 hc hd ha hδ hδ1 f)

def filledCylinderWeightedFlatAngularHessianSource : FilledCylinderSource a α :=
  filledCylinderHigherWeightedFlatSource hα hα1.le hc hd hδ hδ1.le f-
    filledCylinderWeightedFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1 f

theorem filledCylinderWeightedFlatAngularHessianSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedFlatAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*wholeCylinderFlatAngularHessian (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1.val p.2 := by
  change values (filledCylinderHigherWeightedFlatSource hα hα1.le hc hd hδ hδ1.le f) p-
    values (filledCylinderWeightedFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p=_
  rw [filledCylinderWeightedFlatRadialHessianSource_values]
  have hQ : values (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) (p.1.val,p.2)=
      Real.exp (-δ*p.1.val)*values (filledCylinderHigherWeightedFlatSource hα hα1.le hc hd hδ hδ1.le f) p := by
    rw [filledCylinderHigherFlatGlobalSource,filledCylinderGlobalExtensionCLM_on_end,
      filledCylinderHigherFlatSource_weight_factor]
  have he : Real.exp (δ*p.1.val)*Real.exp (-δ*p.1.val)=1 := by
    rw [← Real.exp_add,show δ*p.1.val+-δ*p.1.val=0 by ring,Real.exp_zero]
  change _=Real.exp (δ*p.1.val)*(values (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) (p.1.val,p.2)-globalSymmetricPoissonDefect (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1.val p.2)
  rw [hQ,mul_sub,← mul_assoc,he,one_mul]

theorem norm_filledCylinderWeightedFlatAngularHessianSource_le :
    ‖filledCylinderWeightedFlatAngularHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤
      (1+weightedRadialPoissonHolderConstant α δ)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
  apply (norm_sub_le _ _).trans
  exact (add_le_add (norm_filledCylinderHigherWeightedFlatSource_le hα hα1.le hc hd hδ hδ1.le f)
    (norm_filledCylinderWeightedFlatRadialHessianSource_le hα hα1 hc hd ha hδ hδ1 f)).trans_eq (by ring)
end
end Steklov.Realization.Analytic
