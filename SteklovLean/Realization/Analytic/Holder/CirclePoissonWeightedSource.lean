module

public import SteklovLean.Realization.Analytic.ExponentialConjugateHolder
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonWeightedJoint

@[expose] public section

/-! Complete joint Holder carrier of the actual weighted mean-zero
Poisson continuation, with exact values and an explicit norm bound. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Holder
open MeasureTheory Neck
local instance localInstance_61ce12a9_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {α : ℝ≥0} (hα1 : (α : ℝ)<1) {δ : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1)
    (q : Source (AddCircle (2*Real.pi)) α)
    (hmean : (∫ θ, values q θ ∂AddCircle.haarAddCircle)=0)
include hmean hα1 hδ hδ1

theorem weightedPoissonRetraction_joint_holder (p z : GlobalAngularCylinder) :
    |Real.exp (δ*p.1)*halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 p)-
      Real.exp (δ*z.1)*halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 z)|≤
      weightedPoissonJointConstant α*‖q‖*(dist p z)^(α : ℝ) := by
  have hJ := poissonJointHolderConstant_nonneg α
  have h := exponentialConjugate_holder hα1.le hδ hδ1
    (M := (Real.exp 1+12)*‖q‖)
    (K := ((Real.exp 2+12*Real.exp 1)*poissonJointHolderConstant α)*‖q‖)
    (by positivity) (by positivity)
    (fun p => halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 p))
    (weightedPoissonRetraction_point_bound hα1 hδ hδ1 q hmean)
    (fun p z hpz => weightedPoissonRetraction_local_increment hα1 hδ hδ1 q hmean p z hpz) p z
  have he : weightedPoissonJointConstant α*‖q‖=
      ((Real.exp 2+12*Real.exp 1)*poissonJointHolderConstant α)*‖q‖+2*((Real.exp 1+12)*‖q‖) := by
    unfold weightedPoissonJointConstant
    ring
  rw [he]
  exact h

def weightedPoissonRetractionBounded : GlobalAngularCylinder →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => Real.exp (δ*p.1)*halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 p))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((halfCylinderPoisson (sourceToContinuousCLM α q)).continuous.comp (filledCylinderRetraction 0).continuous))
    ((Real.exp 1+12)*‖q‖)
    (fun p => by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using
        weightedPoissonRetraction_point_bound hα1 hδ hδ1 q hmean p)

def weightedPoissonJointSource : Source GlobalAngularCylinder α :=
  ofBounded (weightedPoissonRetractionBounded hα1 hδ hδ1 q hmean)
    (weightedPoissonJointConstant α*‖q‖)
    (weightedPoissonRetraction_joint_holder hα1 hδ hδ1 q hmean)

theorem weightedPoissonJointSource_values (p : GlobalAngularCylinder) :
    values (weightedPoissonJointSource hα1 hδ hδ1 q hmean) p=
      Real.exp (δ*p.1)*halfCylinderPoisson (sourceToContinuousCLM α q) (filledCylinderRetraction 0 p) := rfl

theorem norm_weightedPoissonJointSource_le :
    ‖weightedPoissonJointSource hα1 hδ hδ1 q hmean‖≤weightedPoissonJointConstant α*‖q‖ := by
  have hJ := poissonJointHolderConstant_nonneg α
  have hC := weightedPoissonJointConstant_nonneg α
  apply (norm_ofBounded_le _ (mul_nonneg hC (norm_nonneg q)) _).trans
  apply max_le
  · apply (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg q)
    unfold weightedPoissonJointConstant
    nlinarith [mul_nonneg (by positivity : 0≤Real.exp 2+12*Real.exp 1) hJ,Real.exp_pos (1 : ℝ)]
  · exact le_rfl
end
end Steklov.Realization.Analytic.Holder
