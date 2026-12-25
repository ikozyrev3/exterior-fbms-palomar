module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedMixedRadial
public import SteklovLean.Realization.Analytic.WholeCylinderFlatMixedSource

@[expose] public section

/-! The actual exponentially conjugated mixed Hessian belongs to the
complete joint Holder carrier with an original-source norm bound. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_ff9bb05e_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def weightedMixedPoissonHolderConstant (α : ℝ≥0) (δ : ℝ) : ℝ :=
  weightedMixedRadialLocalConstant α δ+Real.exp 1*weightedMixedAngularHolderConstant α δ+
    2*weightedPoissonDefectBound α δ

theorem weightedMixedPoissonHolderConstant_nonneg {α : ℝ≥0} {δ : ℝ}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hδ1 : δ<1) :
    0≤weightedMixedPoissonHolderConstant α δ := by
  have hR := weightedRadialPoissonHolderConstant_nonneg hα hα1 hδ1
  have hB := weightedPoissonDefectBound_nonneg α δ
  unfold weightedMixedPoissonHolderConstant weightedMixedRadialLocalConstant weightedMixedAngularHolderConstant
  positivity

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

theorem filledCylinderWeighted_mixedBochner_joint_local (p z : GlobalAngularCylinder) (hpz : dist p z≤1) :
    Real.exp (δ*p.1)*|globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1 p.2-globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) z.1 z.2|≤
      (weightedMixedRadialLocalConstant α δ+Real.exp 1*weightedMixedAngularHolderConstant α δ)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(dist p z)^(α : ℝ) := by
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by have hC := filledCylinderHigherHolderConstant_nonneg α; positivity
  have hR : 0≤weightedMixedRadialLocalConstant α δ := by
    have hC := weightedRadialPoissonHolderConstant_nonneg hα hα1 hδ1
    have hB := weightedPoissonDefectBound_nonneg α δ
    unfold weightedMixedRadialLocalConstant weightedMixedAngularHolderConstant
    positivity
  have hA : 0≤weightedMixedAngularHolderConstant α δ := by
    unfold weightedMixedAngularHolderConstant
    positivity [weightedPoissonDefectBound_nonneg α δ]
  have hdR : |p.1-z.1|≤dist p z := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hdA : dist p.2 z.2≤dist p z := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hr := filledCylinderWeighted_mixed_radial_local hα hα1 hc hd ha hδ hδ1 f p.1 z.1 (hdR.trans hpz) p.2
  have hr' := hr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hdR α.property) (mul_nonneg hR hN))
  have hang := filledCylinderWeighted_mixed_angle_holder hα hα1 hc hd ha hδ hδ1 f z.1 p.2 z.2
  rw [← globalPoissonMixedDefectBochner_value hα,← globalPoissonMixedDefectBochner_value hα] at hang
  have hang' := hang.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hdA α.property) (mul_nonneg hA hN))
  have he : Real.exp (δ*p.1)≤Real.exp 1*Real.exp (δ*z.1) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd : δ*(p.1-z.1)≤1 :=
      (mul_le_mul_of_nonneg_left (le_abs_self (p.1-z.1)) hδ).trans
        ((mul_le_of_le_one_left (abs_nonneg _) hδ1.le).trans (hdR.trans hpz))
    linarith
  have haa := (mul_le_mul_of_nonneg_right he
    (abs_nonneg (globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) z.1 p.2-globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) z.1 z.2))).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hang' (Real.exp_pos (1 : ℝ)).le)
  have heq : globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1 p.2-globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) z.1 z.2=
      (globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1 p.2-globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) z.1 p.2)+
      (globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) z.1 p.2-globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) z.1 z.2) := by ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le).trans
    (by nlinarith only [hr',haa])

theorem filledCylinderWeighted_mixedBochner_conjugated_holder (p z : GlobalAngularCylinder) :
    |Real.exp (δ*p.1)*globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1 p.2-Real.exp (δ*z.1)*globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) z.1 z.2|≤
      weightedMixedPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)*(dist p z)^(α : ℝ) := by
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by have hC := filledCylinderHigherHolderConstant_nonneg α; positivity
  have hR : 0≤weightedMixedRadialLocalConstant α δ := by
    have hC := weightedRadialPoissonHolderConstant_nonneg hα hα1 hδ1
    have hB := weightedPoissonDefectBound_nonneg α δ
    unfold weightedMixedRadialLocalConstant weightedMixedAngularHolderConstant
    positivity
  have hA : 0≤weightedMixedAngularHolderConstant α δ := by
    unfold weightedMixedAngularHolderConstant
    positivity [weightedPoissonDefectBound_nonneg α δ]
  have h := exponentialConjugate_holder hα1.le hδ hδ1.le
    (M := weightedPoissonDefectBound α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))
    (K := (weightedMixedRadialLocalConstant α δ+Real.exp 1*weightedMixedAngularHolderConstant α δ)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))
    (by positivity [weightedPoissonDefectBound_nonneg α δ]) (by positivity)
    (fun x => globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) x.1 x.2)
    (by
      intro x
      exact (filledCylinderWeighted_mixedBochner_bound hα hα1.le hc hd ha hδ hδ1 f x.1 x.2).trans_eq (by ring))
    (fun x y hxy => filledCylinderWeighted_mixedBochner_joint_local hα hα1 hc hd ha hδ hδ1 f x y hxy) p z
  have he : weightedMixedPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)=
      (weightedMixedRadialLocalConstant α δ+Real.exp 1*weightedMixedAngularHolderConstant α δ)*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)+
      2*(weightedPoissonDefectBound α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖)) := by unfold weightedMixedPoissonHolderConstant; ring
  rw [he]
  exact h

def filledCylinderWeightedMixedPoissonBounded : GlobalAngularCylinder →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => Real.exp (δ*p.1)*globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1 p.2)
    (by
      change Continuous (fun p => Real.exp (δ*p.1)*values
        (wholeCylinderFlatMixedSource hα hα1 (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f)) p)
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (values _).continuous)
    (weightedPoissonDefectBound α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))
    (fun p => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _) ]
      exact (filledCylinderWeighted_mixedBochner_bound hα hα1.le hc hd ha hδ hδ1 f p.1 p.2).trans_eq (by ring))

def filledCylinderWeightedMixedPoissonSource : Source GlobalAngularCylinder α :=
  ofBounded (filledCylinderWeightedMixedPoissonBounded hα hα1 hc hd ha hδ hδ1 f)
    (weightedMixedPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖))
    (filledCylinderWeighted_mixedBochner_conjugated_holder hα hα1 hc hd ha hδ hδ1 f)

theorem filledCylinderWeightedMixedPoissonSource_values (p : GlobalAngularCylinder) :
    values (filledCylinderWeightedMixedPoissonSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1)*globalPoissonMixedDefectBochner (filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f) p.1 p.2 := rfl

theorem norm_filledCylinderWeightedMixedPoissonSource_le :
    ‖filledCylinderWeightedMixedPoissonSource hα hα1 hc hd ha hδ hδ1 f‖≤
      weightedMixedPoissonHolderConstant α δ*((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by
  have hN : 0≤((14+8*filledCylinderHigherHolderConstant α)*‖f‖) := by have hC := filledCylinderHigherHolderConstant_nonneg α; positivity
  have hB := weightedPoissonDefectBound_nonneg α δ
  have hC := weightedMixedPoissonHolderConstant_nonneg hα hα1 hδ1
  have hR : 0≤weightedMixedRadialLocalConstant α δ := by
    have hC := weightedRadialPoissonHolderConstant_nonneg hα hα1 hδ1
    have hB := weightedPoissonDefectBound_nonneg α δ
    unfold weightedMixedRadialLocalConstant weightedMixedAngularHolderConstant
    positivity
  have hA : 0≤weightedMixedAngularHolderConstant α δ := by
    unfold weightedMixedAngularHolderConstant
    positivity
  apply (norm_ofBounded_le _ (mul_nonneg hC hN) _).trans
  apply max_le
  · apply (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (mul_nonneg hB hN) _).trans
    apply mul_le_mul_of_nonneg_right _ hN
    unfold weightedMixedPoissonHolderConstant
    nlinarith [mul_nonneg (Real.exp_pos (1 : ℝ)).le hA]
  · exact le_rfl
end
end Steklov.Realization.Analytic
