module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherClosedAngularHessian
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedHigherHessians
public import SteklovLean.Realization.Analytic.Holder.WeightedForwardDerivativeBound

@[expose] public section

/-! An actual weighted radial first-derivative bound of the original
higher Green solution, including its closed boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_03f5ee32_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)
include hα1 hc hd ha hδ hδ1

theorem filledCylinderHigherPhysicalContinuation_weighted_bound {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|filledCylinderHigherPhysicalContinuation hα c d δ f θ t|≤
      filledCylinderHigherHolderConstant α*‖f‖ := by
  have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
  have h := (abs_values_le_norm (filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f)
    ((⟨t,ht⟩ : Ici a),θ)).trans (norm_filledCylinderHigherWeightedSource_le hα hα1.le hc hd hδ hδ1.le f)
  unfold filledCylinderHigherPhysicalContinuation filledCylinderWeightedContinuation
  rw [hr,abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add,
    show δ*t+-δ*t=0 by ring,Real.exp_zero,one_mul]
  exact h

theorem filledCylinderHigherPhysicalContinuation_weighted_radial_bound
    (hw : zeroField a=c) (hc1 : c≤4/5) (hcritical : d=1-2*c^2) {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|derivWithin (filledCylinderHigherPhysicalContinuation hα c d δ f θ) (Ici a) t|≤
      (2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherRadialConstant α δ)*‖f‖ := by
  let u := filledCylinderHigherPhysicalContinuation hα c d δ f θ
  let R := filledCylinderHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1.le f
  let H := filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f
  have hnorm := norm_filledCylinderWeightedHigherRadialHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1
  have hM : 0≤filledCylinderHigherHolderConstant α*‖f‖ :=
    mul_nonneg (filledCylinderHigherHolderConstant_nonneg α) (norm_nonneg f)
  have hH : 0≤filledCylinderWeightedHigherRadialConstant α δ*‖f‖ := (norm_nonneg H).trans hnorm
  have hf (x : ℝ) (hx : a≤x) : HasDerivWithinAt u (derivWithin u (Ici a) x) (Ici a) x := by
    rw [derivWithin_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1.le hw hcritical f hx]
    exact hasDerivWithinAt_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1.le hw hcritical f hx θ
  have hg (x : ℝ) (hx : a≤x) : HasDerivWithinAt (fun s => derivWithin u (Ici a) s)
      (values R (halfLineRetraction a x,θ)) (Ici a) x := by
    have hr : halfLineRetraction a x=(⟨x,hx⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx)
    rw [hr]
    exact hasDerivWithinAt_derivWithin_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1.le hw hcritical f hx θ
  have hb (x : ℝ) (hx : a≤x) := filledCylinderHigherPhysicalContinuation_weighted_bound hα hα1 hc hd ha hδ hδ1 f hx θ
  have hh (x : ℝ) (hx : a≤x) : Real.exp (δ*x)*|values R (halfLineRetraction a x,θ)|≤
      filledCylinderWeightedHigherRadialConstant α δ*‖f‖ := by
    have hr : halfLineRetraction a x=(⟨x,hx⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx)
    have h := (abs_values_le_norm H ((⟨x,hx⟩ : Ici a),θ)).trans hnorm
    rw [filledCylinderWeightedHigherRadialHessianSource_values,abs_mul,abs_of_pos (Real.exp_pos _)] at h
    rw [hr]
    exact h
  have h := weighted_forward_first_derivative_bound hδ hM hH u
    (fun s => derivWithin u (Ici a) s) (fun s => values R (halfLineRetraction a s,θ)) hf hg hb hh ht
  exact h.trans_eq (by ring)
theorem hasDerivAt_angular_filledCylinderHigherClosedAngularField {t : ℝ} (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1.le f
      (y : AddCircle (2*Real.pi)) t)
      (values (filledCylinderHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1.le f)
        ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
  let Q := filledCylinderHigherFlatGlobalSource hα hα1.le hc hd ha hδ hδ1.le f
  let hq := fun s => filledCylinderHigherFlatGlobalSource_moment_low hα hα1.le hc hd ha hδ hδ1.le f false 0 (by omega) s
  let J := filledCylinderFlatCorrectionBoundaryJet hα hα1 hc hd ha hδ hδ1.le f
  let τ : Ici (0 : ℝ) := ⟨t-a,sub_nonneg.mpr ht⟩
  have hv : values (filledCylinderHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1.le f)
      ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))=
      wholeCylinderFlatAngularHessian Q t (x : AddCircle (2*Real.pi))+
        halfCylinderPoisson (sourceToContinuousCLM α J.val.2.2) (τ,(x : AddCircle (2*Real.pi))) := by
    change (values Q (t,(x : AddCircle (2*Real.pi)))-
      values (filledCylinderFlatRadialHessianSource hα hα1 hc hd ha hδ hδ1.le f) (t,(x : AddCircle (2*Real.pi))))+_=_
    rw [filledCylinderFlatRadialHessianSource_values]
    rfl
  rw [hv]
  change HasDerivAt (fun y : ℝ => wholeCylinderFlatAngularCircle hα Q hq t (y : AddCircle (2*Real.pi))+
    halfCylinderPoisson J.val.2.1 (τ,(y : AddCircle (2*Real.pi)))) _ x
  simpa only [Pi.add_apply] using! (hasDerivAt_angular_wholeCylinderFlatAngularCircle hα Q hq t x).add
    (halfCylinderPoisson_jet_second J τ x)

theorem filledCylinderHigherPhysicalContinuation_weighted_angular_bound
    (hw : zeroField a=c) (hc1 : c≤4/5) (hcritical : d=1-2*c^2) {t : ℝ} (ht : a≤t) (x : ℝ) :
    Real.exp (δ*t)*|deriv (fun y : ℝ => filledCylinderHigherPhysicalContinuation hα c d δ f
      (y : AddCircle (2*Real.pi)) t) x|≤
      (2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherAngularConstant α δ)*‖f‖ := by
  let E := Real.exp (δ*t)
  let A := fun y : ℝ => filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1.le f (y : AddCircle (2*Real.pi)) t
  let U := fun y : ℝ => E*filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t
  let R := filledCylinderHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1.le f
  let H := filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f
  have hnorm := norm_filledCylinderWeightedHigherAngularHessianSource_uniform hα hα1 hc hd ha hδ hδ1 f hw hc1
  have hM : 0≤filledCylinderHigherHolderConstant α*‖f‖ :=
    mul_nonneg (filledCylinderHigherHolderConstant_nonneg α) (norm_nonneg f)
  have hH : 0≤filledCylinderWeightedHigherAngularConstant α δ*‖f‖ := (norm_nonneg H).trans hnorm
  have hf (y : ℝ) (_hy : x≤y) : HasDerivWithinAt U (E*A y) (Ici x) y :=
    ((hasDerivAt_angular_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1.le hw hcritical f ht y).const_mul E).hasDerivWithinAt
  have hg (y : ℝ) (_hy : x≤y) : HasDerivWithinAt (fun z => E*A z)
      (E*values R ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi)))) (Ici x) y :=
    ((hasDerivAt_angular_filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1 f ht y).const_mul E).hasDerivWithinAt
  have hb (y : ℝ) (_hy : x≤y) : Real.exp ((0 : ℝ)*y)*|U y|≤filledCylinderHigherHolderConstant α*‖f‖ := by
    simpa only [U,E,mul_zero,zero_mul,Real.exp_zero,one_mul,abs_mul,abs_of_pos (Real.exp_pos _)] using
      filledCylinderHigherPhysicalContinuation_weighted_bound hα hα1 hc hd ha hδ hδ1 f ht (y : AddCircle (2*Real.pi))
  have hh (y : ℝ) (_hy : x≤y) : Real.exp ((0 : ℝ)*y)*|E*values R ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi)))|≤
      filledCylinderWeightedHigherAngularConstant α δ*‖f‖ := by
    have h := (abs_values_le_norm H ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi)))).trans hnorm
    rw [filledCylinderWeightedHigherAngularHessianSource_values,abs_mul,abs_of_pos (Real.exp_pos _)] at h
    simpa only [E,zero_mul,Real.exp_zero,one_mul,abs_mul,abs_of_pos (Real.exp_pos _)] using h
  have h := weighted_forward_first_derivative_bound (δ := 0) (by norm_num) hM hH U
    (fun y => E*A y) (fun y => E*values R ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi)))) hf hg hb hh (t := x) le_rfl
  rw [angular_deriv_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1.le hw hcritical f ht x]
  have h' : E*|A x|≤2*(filledCylinderHigherHolderConstant α*‖f‖)+filledCylinderWeightedHigherAngularConstant α δ*‖f‖ := by
    simpa only [E,zero_mul,Real.exp_zero,one_mul,abs_mul,abs_of_pos (Real.exp_pos _)] using h
  exact h'.trans_eq (by ring)

end
end Steklov.Realization.Analytic
