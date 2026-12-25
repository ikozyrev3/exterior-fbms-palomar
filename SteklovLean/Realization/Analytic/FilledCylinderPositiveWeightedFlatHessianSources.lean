module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherHessianSources
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedMixedSource

@[expose] public section

/-! Actual weighted flat Poisson estimates for every c>0 with d=1-2*c^2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_2351ca9c_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

def filledCylinderWeightedFlatRadialHessianSource_positive : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderWeightedRadialPoissonSource_positive hα hα1 hc hcritical ha hδ hδ1 f)

theorem filledCylinderWeightedFlatRadialHessianSource_values_positive (p : FilledCylinder a) :
    values (filledCylinderWeightedFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*globalSymmetricPoissonDefect (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) p.1.val p.2 := by
  exact filledCylinderWeightedRadialPoissonSource_values_positive hα hα1 hc hcritical ha hδ hδ1 f (filledCylinderInclusion a p)

theorem norm_filledCylinderWeightedFlatRadialHessianSource_le_positive :
    ‖filledCylinderWeightedFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤weightedRadialPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) :=
  (norm_nonexpandingSourcePullback_le _ _ _).trans
    (norm_filledCylinderWeightedRadialPoissonSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f)

def filledCylinderWeightedFlatMixedHessianSource_positive : FilledCylinderSource a α :=
  nonexpandingSourcePullback (filledCylinderInclusion a) (lipschitzWith_filledCylinderInclusion a)
    (filledCylinderWeightedMixedPoissonSource_positive hα hα1 hc hcritical ha hδ hδ1 f)

theorem filledCylinderWeightedFlatMixedHessianSource_values_positive (p : FilledCylinder a) :
    values (filledCylinderWeightedFlatMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) p.1.val p.2 := by
  exact filledCylinderWeightedMixedPoissonSource_values_positive hα hα1 hc hcritical ha hδ hδ1 f (filledCylinderInclusion a p)

theorem norm_filledCylinderWeightedFlatMixedHessianSource_le_positive :
    ‖filledCylinderWeightedFlatMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤weightedMixedPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) :=
  (norm_nonexpandingSourcePullback_le _ _ _).trans
    (norm_filledCylinderWeightedMixedPoissonSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f)

def filledCylinderWeightedFlatAngularHessianSource_positive : FilledCylinderSource a α :=
  filledCylinderHigherWeightedFlatSource_positive hα hα1.le hc hcritical hδ hδ1.le f-
    filledCylinderWeightedFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f

theorem filledCylinderWeightedFlatAngularHessianSource_values_positive (p : FilledCylinder a) :
    values (filledCylinderWeightedFlatAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*wholeCylinderFlatAngularHessian (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) p.1.val p.2 := by
  change values (filledCylinderHigherWeightedFlatSource_positive hα hα1.le hc hcritical hδ hδ1.le f) p-
    values (filledCylinderWeightedFlatRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=_
  rw [filledCylinderWeightedFlatRadialHessianSource_values_positive]
  have hQ : values (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (p.1.val,p.2)=
      Real.exp (-δ*p.1.val)*values (filledCylinderHigherWeightedFlatSource_positive hα hα1.le hc hcritical hδ hδ1.le f) p := by
    rw [filledCylinderHigherFlatGlobalSource_positive,filledCylinderGlobalExtensionCLM_on_end,
      filledCylinderHigherFlatSource_weight_factor_positive]
  have he : Real.exp (δ*p.1.val)*Real.exp (-δ*p.1.val)=1 := by
    rw [← Real.exp_add,show δ*p.1.val+-δ*p.1.val=0 by ring,Real.exp_zero]
  change _=Real.exp (δ*p.1.val)*(values (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) (p.1.val,p.2)-globalSymmetricPoissonDefect (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) p.1.val p.2)
  rw [hQ,mul_sub,← mul_assoc,he,one_mul]

theorem norm_filledCylinderWeightedFlatAngularHessianSource_le_positive :
    ‖filledCylinderWeightedFlatAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      (1+weightedRadialPoissonHolderConstant α δ)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
  apply (norm_sub_le _ _).trans
  exact (add_le_add (norm_filledCylinderHigherWeightedFlatSource_le_positive hα hα1.le hc hcritical hδ hδ1.le f)
    (norm_filledCylinderWeightedFlatRadialHessianSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f)).trans_eq (by ring)
end
end Steklov.Realization.Analytic
