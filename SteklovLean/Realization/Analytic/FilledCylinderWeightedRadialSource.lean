module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedLeftSource
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedRightSource
public import SteklovLean.Realization.Analytic.NeckGlobalSymmetricPoissonDefect

@[expose] public section

/-! The actual exponentially conjugated flat radial Hessian is a genuine
joint Holder Source, assembled from its two proved integral contributions. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_d28f5655_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def weightedRadialPoissonHolderConstant (α : ℝ≥0) (δ : ℝ) : ℝ :=
  (weightedRightPoissonHolderConstant α+weightedLeftPoissonHolderConstant α δ)/2

theorem weightedRadialPoissonHolderConstant_nonneg {α : ℝ≥0} {δ : ℝ}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hδ1 : δ<1) :
    0≤weightedRadialPoissonHolderConstant α δ :=
  div_nonneg (add_nonneg (weightedRightPoissonHolderConstant_nonneg hα hα1)
    (weightedLeftPoissonHolderConstant_nonneg hα hα1 hδ1)) (by norm_num)

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

def filledCylinderWeightedRadialPoissonSource : Source GlobalAngularCylinder α :=
  (1/2 : ℝ) • (filledCylinderWeightedRightPoissonSource hα hα1 hc hd ha hδ hδ1.le f+
    filledCylinderWeightedLeftPoissonSource hα hα1 hc hd ha hδ hδ1 f)

theorem filledCylinderWeightedRadialPoissonSource_values (p : GlobalAngularCylinder) :
    values (filledCylinderWeightedRadialPoissonSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1)*globalSymmetricPoissonDefect
        (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1 p.2 := by
  change (1/2 : ℝ)*(values (filledCylinderWeightedRightPoissonSource hα hα1 hc hd ha hδ hδ1.le f) p+
    values (filledCylinderWeightedLeftPoissonSource hα hα1 hc hd ha hδ hδ1 f) p)=_
  rw [filledCylinderWeightedRightPoissonSource_values,filledCylinderWeightedLeftPoissonSource_values]
  unfold globalSymmetricPoissonDefect
  simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
  ring

theorem norm_filledCylinderWeightedRadialPoissonSource_le :
    ‖filledCylinderWeightedRadialPoissonSource hα hα1 hc hd ha hδ hδ1 f‖≤
      weightedRadialPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
  unfold filledCylinderWeightedRadialPoissonSource
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ)≤1/2)).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (norm_filledCylinderWeightedRightPoissonSource_le hα hα1 hc hd ha hδ hδ1.le f)
    (norm_filledCylinderWeightedLeftPoissonSource_le hα hα1 hc hd ha hδ hδ1 f))
      (by norm_num : (0 : ℝ)≤1/2)).trans_eq (by unfold weightedRadialPoissonHolderConstant; ring)

end
end Steklov.Realization.Analytic
