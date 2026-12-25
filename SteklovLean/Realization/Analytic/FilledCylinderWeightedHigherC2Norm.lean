module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedHigherC2Jet

@[expose] public section

/-! Uniform original-source complete C2,alpha norm bound for the concrete
weighted higher Green field, with every exponential product term. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck

theorem norm_weightedC2Coordinates_le {a δ : ℝ} {α : ℝ≥0} (hδ : 0≤δ) (hδ1 : δ≤1)
    (V R A RR RA AA : FilledCylinderSource a α) :
    ‖(![V,δ • V+R,A,δ^2 • V+(2*δ) • R+RR,δ • A+RA,AA] : FilledC2HolderAmbient a α)‖≤
      3*‖V‖+3*‖R‖+2*‖A‖+‖RR‖+‖RA‖+‖AA‖ := by
  have hm (U : FilledCylinderSource a α) : ‖δ • U‖≤‖U‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hδ]
    exact mul_le_of_le_one_left (norm_nonneg U) hδ1
  have hm2 : ‖δ^2 • V‖≤‖V‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg δ)]
    exact mul_le_of_le_one_left (norm_nonneg V) (by nlinarith)
  have h2 : ‖(2*δ) • R‖≤2*‖R‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*δ)]
    nlinarith only [mul_le_mul_of_nonneg_right hδ1 (norm_nonneg R)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖V‖≤_
    nlinarith only [norm_nonneg V,norm_nonneg R,norm_nonneg A,norm_nonneg RR,norm_nonneg RA,norm_nonneg AA]
  · change ‖δ • V+R‖≤_
    exact (norm_add_le _ _).trans (by nlinarith only [hm V,norm_nonneg V,norm_nonneg R,norm_nonneg A,norm_nonneg RR,norm_nonneg RA,norm_nonneg AA])
  · change ‖A‖≤_
    nlinarith only [norm_nonneg V,norm_nonneg R,norm_nonneg A,norm_nonneg RR,norm_nonneg RA,norm_nonneg AA]
  · change ‖δ^2 • V+(2*δ) • R+RR‖≤_
    exact (norm_add_le _ _).trans (by nlinarith only [norm_add_le (δ^2 • V) ((2*δ) • R),hm2,h2,norm_nonneg V,norm_nonneg R,norm_nonneg A,norm_nonneg RR,norm_nonneg RA,norm_nonneg AA])
  · change ‖δ • A+RA‖≤_
    exact (norm_add_le _ _).trans (by nlinarith only [hm A,norm_nonneg V,norm_nonneg R,norm_nonneg A,norm_nonneg RR,norm_nonneg RA,norm_nonneg AA])
  · change ‖AA‖≤_
    nlinarith only [norm_nonneg V,norm_nonneg R,norm_nonneg A,norm_nonneg RR,norm_nonneg RA,norm_nonneg AA]

def filledCylinderWeightedHigherC2Constant (α : ℝ≥0) (δ : ℝ) : ℝ :=
  33*filledCylinderHigherHolderConstant α+13*filledCylinderWeightedHigherRadialConstant α δ+
    9*filledCylinderWeightedHigherAngularConstant α δ+6*filledCylinderWeightedHigherMixedConstant α δ

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (hw : zeroField a=c) (hc1 : c≤4/5)
    (hcritical : d=1-2*c^2) (f : FilledCylinderSource a α)

theorem norm_filledCylinderWeightedHigherC2Jet_uniform :
    ‖filledCylinderWeightedHigherC2Jet hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f‖≤
      filledCylinderWeightedHigherC2Constant α δ*‖f‖ := by
  have h := norm_weightedC2Coordinates_le hδ hδ1.le (filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f) (filledCylinderWeightedHigherRadialFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f) (filledCylinderWeightedHigherAngularFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f) (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f)
  change ‖filledCylinderWeightedHigherCoordinates hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f‖≤_
  have hV := norm_filledCylinderHigherWeightedSource_le hα hα1.le hc hd hδ hδ1.le f
  have hR := norm_filledCylinderWeightedHigherRadialFirstSource_uniform hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f
  have hA := norm_filledCylinderWeightedHigherAngularFirstSource_uniform hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f
  have hRR := norm_filledCylinderWeightedHigherRadialHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1
  have hRA := norm_filledCylinderWeightedHigherMixedHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1
  have hAA := norm_filledCylinderWeightedHigherAngularHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1
  unfold filledCylinderWeightedHigherCoordinates filledCylinderWeightedHigherC2Constant
  nlinarith only [h,hV,hR,hA,hRR,hRA,hAA]
end
end Steklov.Realization.Analytic
