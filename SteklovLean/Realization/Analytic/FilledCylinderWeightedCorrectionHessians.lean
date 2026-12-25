module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonWeightedSecond

@[expose] public section

/-! Actual exponentially weighted Robin correction Hessians on the
closed end, with explicit control by the weighted boundary jet norm. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_9c40a54d_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)

def filledCylinderWeightedCorrectionAngularHessianSource : FilledCylinderSource a α :=
  Real.exp (δ*a) • nonexpandingSourcePullback (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a)
    (weightedPoissonSecondAngularSource hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))

theorem filledCylinderWeightedCorrectionAngularHessianSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedCorrectionAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*values (filledCylinderFlatCorrectionAngularHessianSource hα hα1 hc hd ha hδ hδ1 f) p := by
  change Real.exp (δ*a)*values (weightedPoissonSecondAngularSource hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)) (filledCylinderZeroShift a p)=
    Real.exp (δ*p.1.val)*values (halfCylinderPoissonHolderSource hα1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f).val.2.2) (filledCylinderZeroShift a p)
  rw [weightedPoissonSecondAngularSource_values,halfCylinderPoissonHolderSource_values]
  change Real.exp (δ*a)*(Real.exp (δ*(p.1.val-a))*_)=Real.exp (δ*p.1.val)*_
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem norm_filledCylinderWeightedCorrectionAngularHessianSource_le :
    ‖filledCylinderWeightedCorrectionAngularHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤
      (weightedPoissonJointConstant α)*‖Real.exp (δ*a) • (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)‖ := by
  unfold filledCylinderWeightedCorrectionAngularHessianSource
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have h := (norm_nonexpandingSourcePullback_le (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a) (weightedPoissonSecondAngularSource hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))).trans (norm_weightedPoissonSecondAngularSource_le hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos (δ*a)).le).trans_eq
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  ring

def filledCylinderWeightedCorrectionRadialHessianSource : FilledCylinderSource a α :=
  Real.exp (δ*a) • nonexpandingSourcePullback (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a)
    (weightedPoissonSecondRadialSource hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))

theorem filledCylinderWeightedCorrectionRadialHessianSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedCorrectionRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*values (filledCylinderFlatCorrectionRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) p := by
  change Real.exp (δ*a)*values (weightedPoissonSecondRadialSource hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)) (filledCylinderZeroShift a p)=
    Real.exp (δ*p.1.val)*values (poissonSecondRadialJointHolderCLM hα1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)) (filledCylinderZeroShift a p)
  rw [weightedPoissonSecondRadialSource_values,poissonSecondRadialJointHolderCLM_values]
  change Real.exp (δ*a)*(Real.exp (δ*(p.1.val-a))*_)=Real.exp (δ*p.1.val)*_
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem norm_filledCylinderWeightedCorrectionRadialHessianSource_le :
    ‖filledCylinderWeightedCorrectionRadialHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤
      (weightedPoissonJointConstant α)*‖Real.exp (δ*a) • (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)‖ := by
  unfold filledCylinderWeightedCorrectionRadialHessianSource
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have h := (norm_nonexpandingSourcePullback_le (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a) (weightedPoissonSecondRadialSource hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))).trans (norm_weightedPoissonSecondRadialSource_le hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos (δ*a)).le).trans_eq
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  ring

def filledCylinderWeightedCorrectionMixedHessianSource : FilledCylinderSource a α :=
  Real.exp (δ*a) • nonexpandingSourcePullback (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a)
    (weightedPoissonMixedSource hα hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))

theorem filledCylinderWeightedCorrectionMixedHessianSource_values (p : FilledCylinder a) :
    values (filledCylinderWeightedCorrectionMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p=
      Real.exp (δ*p.1.val)*values (filledCylinderFlatCorrectionMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) p := by
  change Real.exp (δ*a)*values (weightedPoissonMixedSource hα hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)) (filledCylinderZeroShift a p)=
    Real.exp (δ*p.1.val)*values (poissonMixedJointHolderCLM hα hα1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)) (filledCylinderZeroShift a p)
  rw [weightedPoissonMixedSource_values,poissonMixedJointHolderCLM_values]
  change Real.exp (δ*a)*(Real.exp (δ*(p.1.val-a))*_)=Real.exp (δ*p.1.val)*_
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem norm_filledCylinderWeightedCorrectionMixedHessianSource_le :
    ‖filledCylinderWeightedCorrectionMixedHessianSource hα hα1 hc hd ha hδ hδ1 f‖≤
      (weightedPoissonJointConstant α*conjugateHolderNormConstant α)*‖Real.exp (δ*a) • (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f)‖ := by
  unfold filledCylinderWeightedCorrectionMixedHessianSource
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have h := (norm_nonexpandingSourcePullback_le (filledCylinderZeroShift a) (lipschitzWith_filledCylinderZeroShift a) (weightedPoissonMixedSource hα hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))).trans (norm_weightedPoissonMixedSource_le hα hα1 hδ hδ1 (filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1 f))
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos (δ*a)).le).trans_eq
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  ring


end
end Steklov.Realization.Analytic
