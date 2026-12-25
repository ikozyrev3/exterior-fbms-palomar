module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveFlatSource

@[expose] public section

/-! Actual weighted flat Poisson estimates for every c>0 with d=1-2*c^2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledCylinderHigherWeightedFlatSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : FilledCylinderSource a α :=
  filledCylinderHighSource hα hα1 f-
    sourceProduct (filledCylinderPotentialSource a hα1)
      (filledCylinderHigherWeightedSource_positive hα hα1 hc hcritical hδ hδ1 f)

theorem filledCylinderHigherWeightedFlatSource_values_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (filledCylinderHigherWeightedFlatSource_positive hα hα1 hc hcritical hδ hδ1 f) p=
      values (filledCylinderHighSource hα hα1 f) p-
        2*neckPotential p.1.val*filledCylinderHigherWeightedSum hα c d δ f p := rfl

theorem norm_filledCylinderHigherWeightedFlatSource_le_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherWeightedFlatSource_positive hα hα1 hc hcritical hδ hδ1 f‖≤
      (14+8*filledCylinderHigherHolderConstant α)*‖f‖ := by
  have hP := (norm_sourceProduct_le (filledCylinderPotentialSource a hα1)
    (filledCylinderHigherWeightedSource_positive hα hα1 hc hcritical hδ hδ1 f)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_filledCylinderPotentialSource_le a hα1) (by norm_num : (0 : ℝ)≤2))
      (norm_filledCylinderHigherWeightedSource_le_positive hα hα1 hc hcritical hδ hδ1 f) (norm_nonneg _) (by norm_num : (0 : ℝ)≤2*4))
  exact (norm_sub_le _ _).trans ((add_le_add (norm_filledCylinderHighSource_le hα hα1 f) hP).trans_eq (by ring))

theorem filledCylinderHigherFlatSource_weight_factor_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    values (filledCylinderHigherFlatSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      Real.exp (-δ*p.1.val)*values (filledCylinderHigherWeightedFlatSource_positive hα hα1 hc hcritical hδ hδ1 f) p := by
  change Real.exp (-δ*p.1.val)*values (filledCylinderHighSource hα hα1 f) p-
    (2*neckPotential p.1.val)*(Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedSum hα c d δ f p)=_
  rw [filledCylinderHigherWeightedFlatSource_values_positive]
  ring

def filledCylinderHigherWeightedFlatGlobalSource_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) : Source GlobalAngularCylinder α :=
  filledCylinderGlobalExtensionCLM a α (filledCylinderHigherWeightedFlatSource_positive hα hα1 hc hcritical hδ hδ1 f)

theorem norm_filledCylinderHigherWeightedFlatGlobalSource_le_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) :
    ‖filledCylinderHigherWeightedFlatGlobalSource_positive hα hα1 hc hcritical hδ hδ1 f‖≤
      (14+8*filledCylinderHigherHolderConstant α)*‖f‖ :=
  (norm_filledCylinderGlobalExtensionCLM_apply_le _).trans
    (norm_filledCylinderHigherWeightedFlatSource_le_positive hα hα1 hc hcritical hδ hδ1 f)

theorem filledCylinderHigherFlatGlobalSource_frozen_factor_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α) (p : GlobalAngularCylinder) :
    values (filledCylinderHigherFlatGlobalSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      Real.exp (-δ*(halfLineRetraction a p.1).val)*
        values (filledCylinderHigherWeightedFlatGlobalSource_positive hα hα1 hc hcritical hδ hδ1 f) p := by
  change values (filledCylinderHigherFlatSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
    (halfLineRetraction a p.1,p.2)=_
  rw [filledCylinderHigherFlatSource_weight_factor_positive]
  rfl

end Steklov.Realization.Analytic
