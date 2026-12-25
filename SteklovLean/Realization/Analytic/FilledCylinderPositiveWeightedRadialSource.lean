module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedLeftSource
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedRightSource
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedRadialSource

@[expose] public section

/-! Actual weighted flat Poisson estimates for every c>0 with d=1-2*c^2. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_d7cc6edc_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

def filledCylinderWeightedRadialPoissonSource_positive : Source GlobalAngularCylinder α :=
  (1/2 : ℝ) • (filledCylinderWeightedRightPoissonSource_positive hα hα1 hc hcritical ha hδ hδ1.le f+
    filledCylinderWeightedLeftPoissonSource_positive hα hα1 hc hcritical ha hδ hδ1 f)

theorem filledCylinderWeightedRadialPoissonSource_values_positive (p : GlobalAngularCylinder) :
    values (filledCylinderWeightedRadialPoissonSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p=
      Real.exp (δ*p.1)*globalSymmetricPoissonDefect
        (filledCylinderHigherFlatGlobalSource_positive hα hα1.le hc hcritical ha hδ hδ1.le f) p.1 p.2 := by
  change (1/2 : ℝ)*(values (filledCylinderWeightedRightPoissonSource_positive hα hα1 hc hcritical ha hδ hδ1.le f) p+
    values (filledCylinderWeightedLeftPoissonSource_positive hα hα1 hc hcritical ha hδ hδ1 f) p)=_
  rw [filledCylinderWeightedRightPoissonSource_values_positive,filledCylinderWeightedLeftPoissonSource_values_positive]
  unfold globalSymmetricPoissonDefect
  simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
  ring

theorem norm_filledCylinderWeightedRadialPoissonSource_le_positive :
    ‖filledCylinderWeightedRadialPoissonSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖≤
      weightedRadialPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
  unfold filledCylinderWeightedRadialPoissonSource_positive
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ)≤1/2)).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (norm_filledCylinderWeightedRightPoissonSource_le_positive hα hα1 hc hcritical ha hδ hδ1.le f)
    (norm_filledCylinderWeightedLeftPoissonSource_le_positive hα hα1 hc hcritical ha hδ hδ1 f))
      (by norm_num : (0 : ℝ)≤1/2)).trans_eq (by unfold weightedRadialPoissonHolderConstant; ring)

end
end Steklov.Realization.Analytic
