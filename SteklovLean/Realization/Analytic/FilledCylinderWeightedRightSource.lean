module

public import SteklovLean.Realization.Analytic.ExponentialConjugateHolder
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedRightHolder

@[expose] public section

/-! The actual exponentially conjugated right radial integral belongs to
the complete joint Holder carrier, with an original-source norm bound. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_424a1fff_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def weightedRightPoissonHolderConstant (α : ℝ≥0) : ℝ :=
  4*Real.exp 1*globalPoissonJointHolderConstant α+8*globalPoissonDefectBound α

theorem weightedRightPoissonHolderConstant_nonneg {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) : 0≤weightedRightPoissonHolderConstant α := by
  have hJ : 0≤globalPoissonJointHolderConstant α :=
    add_nonneg (globalPoissonRadialHolderConstant_nonneg hα hα1) (globalPoissonAngularHolderConstant_nonneg hα hα1)
  have hB := globalPoissonDefectBound_nonneg α
  unfold weightedRightPoissonHolderConstant
  positivity

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_rightBochner_conjugated_holder (p z : GlobalAngularCylinder) :
    |Real.exp (δ*p.1)*globalPoissonRadialDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) p.1 p.2-
      Real.exp (δ*z.1)*globalPoissonRadialDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) z.1 z.2|≤
      (weightedRightPoissonHolderConstant α*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))*(dist p z)^(α : ℝ) := by
  let N := (14+8*filledCylinderHigherHolderConstant α)*‖f‖
  have hN : 0≤N := by
    have hC := filledCylinderHigherHolderConstant_nonneg α
    dsimp [N]
    positivity
  have hJ : 0≤globalPoissonJointHolderConstant α :=
    add_nonneg (globalPoissonRadialHolderConstant_nonneg hα hα1) (globalPoissonAngularHolderConstant_nonneg hα hα1)
  have h := exponentialConjugate_holder hα1.le hδ hδ1
    (M := 4*globalPoissonDefectBound α*N) (K := 4*Real.exp 1*globalPoissonJointHolderConstant α*N)
    (by positivity [globalPoissonDefectBound_nonneg α]) (by positivity)
    (fun x => globalPoissonRadialDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) x.1 x.2)
    (fun x => filledCylinderWeighted_rightBochner_point_bound hα hα1.le hc hd ha hδ hδ1 f x.1 x.2)
    (by
      intro x y hxy
      have hi := filledCylinderWeighted_rightBochner_anchored_holder hα hα1 hc hd ha hδ hδ1 f x.1 |x.1-y.1| x y
        (by have h := abs_nonneg (x.1-y.1); linarith)
        (by have h := le_abs_self (x.1-y.1); linarith)
      have hdxy : |x.1-y.1|≤dist x y := by
        rw [Prod.dist_eq,Real.dist_eq]
        exact le_max_left _ _
      have he : Real.exp (δ*|x.1-y.1|)≤Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        exact (mul_le_of_le_one_left (abs_nonneg _) hδ1).trans (hdxy.trans hxy)
      apply hi.trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ)≤4)) hJ) hN)
        (Real.rpow_nonneg (dist_nonneg : 0≤dist x y) _)) p z
  have heq : weightedRightPoissonHolderConstant α*N=
      4*Real.exp 1*globalPoissonJointHolderConstant α*N+2*(4*globalPoissonDefectBound α*N) := by
    unfold weightedRightPoissonHolderConstant
    ring
  change _≤(weightedRightPoissonHolderConstant α*N)*(dist p z)^(α : ℝ)
  rw [heq]
  exact h

def filledCylinderWeightedRightPoissonBounded : GlobalAngularCylinder →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => Real.exp (δ*p.1)*globalPoissonRadialDefectBochner
      (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) p.1 p.2)
    (by
      have he : (fun p : GlobalAngularCylinder => globalPoissonRadialDefectBochner
          (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) p.1 p.2)=
          fun p => globalPoissonRadialDefectIntegral
            (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) p.1 p.2 :=
        funext (fun p => globalPoissonRadialDefectBochner_value hα _ p.1 p.2)
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (he ▸ continuous_globalPoissonRadialDefectIntegral hα _))
    ((4*globalPoissonDefectBound α)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))
    (fun p => by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using
        filledCylinderWeighted_rightBochner_point_bound hα hα1.le hc hd ha hδ hδ1 f p.1 p.2)

def filledCylinderWeightedRightPoissonSource : Source GlobalAngularCylinder α :=
  ofBounded (filledCylinderWeightedRightPoissonBounded hα hα1 hc hd ha hδ hδ1 f)
    (weightedRightPoissonHolderConstant α*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))
    (filledCylinderWeighted_rightBochner_conjugated_holder hα hα1 hc hd ha hδ hδ1 f)

theorem filledCylinderWeightedRightPoissonSource_values (p : GlobalAngularCylinder) :
    values (filledCylinderWeightedRightPoissonSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1)*globalPoissonRadialDefectBochner
        (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1 f) p.1 p.2 := rfl

theorem norm_filledCylinderWeightedRightPoissonSource_le :
    ‖filledCylinderWeightedRightPoissonSource hα hα1 hc hd ha hδ hδ1 f‖≤
      weightedRightPoissonHolderConstant α*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
  have hN : 0≤(14+8*filledCylinderHigherHolderConstant α)*‖f‖ := by
    have hC := filledCylinderHigherHolderConstant_nonneg α
    positivity
  have hB := globalPoissonDefectBound_nonneg α
  have hC := weightedRightPoissonHolderConstant_nonneg hα hα1
  have hJ : 0≤globalPoissonJointHolderConstant α :=
    add_nonneg (globalPoissonRadialHolderConstant_nonneg hα hα1) (globalPoissonAngularHolderConstant_nonneg hα hα1)
  apply (norm_ofBounded_le _ (mul_nonneg hC hN) _).trans
  apply max_le
  · apply (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans
    apply mul_le_mul_of_nonneg_right _ hN
    unfold weightedRightPoissonHolderConstant
    nlinarith [mul_nonneg (Real.exp_pos (1 : ℝ)).le hJ]
  · exact le_rfl

end
end Steklov.Realization.Analytic
