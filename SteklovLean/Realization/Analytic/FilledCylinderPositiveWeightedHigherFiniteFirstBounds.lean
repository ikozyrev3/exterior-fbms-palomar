module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedHigherFirstFields
public import SteklovLean.Realization.Analytic.Holder.WeightedForwardDerivativeBound

@[expose] public section

/-! Actual complete weighted higher regularity for every c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_d4de40c0_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)
include hα1 hc hcritical ha hδ hδ1

theorem filledCylinderHigherPhysicalContinuation_weighted_radial_finite_bound_positive
    (hw : zeroField a=c)  {t : ℝ} (ht : a≤t)
    (θ : AddCircle (2*Real.pi)) :
    Real.exp (δ*t)*|derivWithin (filledCylinderHigherPhysicalContinuation hα c d δ f θ) (Ici a) t|≤
      2*(filledCylinderHigherHolderConstant α*‖f‖)+‖filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := by
  let u := filledCylinderHigherPhysicalContinuation hα c d δ f θ
  let R := filledCylinderHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f
  let H := filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f
  have hnorm : ‖H‖≤‖H‖ := le_rfl
  have hM : 0≤filledCylinderHigherHolderConstant α*‖f‖ :=
    mul_nonneg (filledCylinderHigherHolderConstant_nonneg α) (norm_nonneg f)
  have hH : 0≤‖filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := (norm_nonneg H).trans hnorm
  have hf (x : ℝ) (hx : a≤x) : HasDerivWithinAt u (derivWithin u (Ici a) x) (Ici a) x := by
    rw [derivWithin_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f hx]
    exact hasDerivWithinAt_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f hx θ
  have hg (x : ℝ) (hx : a≤x) : HasDerivWithinAt (fun s => derivWithin u (Ici a) s)
      (values R (halfLineRetraction a x,θ)) (Ici a) x := by
    have hr : halfLineRetraction a x=(⟨x,hx⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx)
    rw [hr]
    exact hasDerivWithinAt_derivWithin_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f hx θ
  have hb (x : ℝ) (hx : a≤x) := filledCylinderHigherPhysicalContinuation_weighted_bound_positive hα hα1 hc hcritical ha hδ hδ1 f hx θ
  have hh (x : ℝ) (hx : a≤x) : Real.exp (δ*x)*|values R (halfLineRetraction a x,θ)|≤
      ‖filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := by
    have hr : halfLineRetraction a x=(⟨x,hx⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx)
    have h := (abs_values_le_norm H ((⟨x,hx⟩ : Ici a),θ)).trans hnorm
    rw [filledCylinderWeightedHigherRadialHessianSource_values_positive,abs_mul,abs_of_pos (Real.exp_pos _)] at h
    rw [hr]
    exact h
  have h := weighted_forward_first_derivative_bound hδ hM hH u
    (fun s => derivWithin u (Ici a) s) (fun s => values R (halfLineRetraction a s,θ)) hf hg hb hh ht
  exact h.trans_eq (by ring)
theorem filledCylinderHigherPhysicalContinuation_weighted_angular_finite_bound_positive
    (hw : zeroField a=c)  {t : ℝ} (ht : a≤t) (x : ℝ) :
    Real.exp (δ*t)*|deriv (fun y : ℝ => filledCylinderHigherPhysicalContinuation hα c d δ f
      (y : AddCircle (2*Real.pi)) t) x|≤
      2*(filledCylinderHigherHolderConstant α*‖f‖)+‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := by
  let E := Real.exp (δ*t)
  let A := fun y : ℝ => filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1.le f (y : AddCircle (2*Real.pi)) t
  let U := fun y : ℝ => E*filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t
  let R := filledCylinderHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1.le f
  let H := filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f
  have hnorm : ‖H‖≤‖H‖ := le_rfl
  have hM : 0≤filledCylinderHigherHolderConstant α*‖f‖ :=
    mul_nonneg (filledCylinderHigherHolderConstant_nonneg α) (norm_nonneg f)
  have hH : 0≤‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := (norm_nonneg H).trans hnorm
  have hf (y : ℝ) (_hy : x≤y) : HasDerivWithinAt U (E*A y) (Ici x) y :=
    ((hasDerivAt_angular_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f ht y).const_mul E).hasDerivWithinAt
  have hg (y : ℝ) (_hy : x≤y) : HasDerivWithinAt (fun z => E*A z)
      (E*values R ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi)))) (Ici x) y :=
    ((hasDerivAt_angular_filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1 f ht y).const_mul E).hasDerivWithinAt
  have hb (y : ℝ) (_hy : x≤y) : Real.exp ((0 : ℝ)*y)*|U y|≤filledCylinderHigherHolderConstant α*‖f‖ := by
    simpa only [U,E,mul_zero,zero_mul,Real.exp_zero,one_mul,abs_mul,abs_of_pos (Real.exp_pos _)] using
      filledCylinderHigherPhysicalContinuation_weighted_bound_positive hα hα1 hc hcritical ha hδ hδ1 f ht (y : AddCircle (2*Real.pi))
  have hh (y : ℝ) (_hy : x≤y) : Real.exp ((0 : ℝ)*y)*|E*values R ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi)))|≤
      ‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := by
    have h := (abs_values_le_norm H ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi)))).trans hnorm
    rw [filledCylinderWeightedHigherAngularHessianSource_values_positive,abs_mul,abs_of_pos (Real.exp_pos _)] at h
    simpa only [E,zero_mul,Real.exp_zero,one_mul,abs_mul,abs_of_pos (Real.exp_pos _)] using h
  have h := weighted_forward_first_derivative_bound (δ := 0) (by norm_num) hM hH U
    (fun y => E*A y) (fun y => E*values R ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi)))) hf hg hb hh (t := x) le_rfl
  rw [angular_deriv_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f ht x]
  have h' : E*|A x|≤2*(filledCylinderHigherHolderConstant α*‖f‖)+‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := by
    simpa only [E,zero_mul,Real.exp_zero,one_mul,abs_mul,abs_of_pos (Real.exp_pos _)] using h
  exact h'.trans_eq (by ring)

theorem filledCylinderWeightedHigherRadialFirstField_finite_bound_positive (hw : zeroField a=c)  (p : FilledCylinder a) :
    |filledCylinderWeightedHigherRadialFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f p|≤
      2*(filledCylinderHigherHolderConstant α*‖f‖)+‖filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := by
  have h := filledCylinderHigherPhysicalContinuation_weighted_radial_finite_bound_positive hα hα1 hc hcritical ha hδ hδ1 f hw p.1.property p.2
  rw [derivWithin_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f p.1.property] at h
  simpa only [filledCylinderWeightedHigherRadialFirstField_positive,abs_mul,abs_of_pos (Real.exp_pos _)] using h


theorem filledCylinderWeightedHigherAngularFirstField_finite_bound_positive (hw : zeroField a=c)  (p : FilledCylinder a) :
    |filledCylinderWeightedHigherAngularFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f p|≤
      2*(filledCylinderHigherHolderConstant α*‖f‖)+‖filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f‖ := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective p.2
  have h := filledCylinderHigherPhysicalContinuation_weighted_angular_finite_bound_positive hα hα1 hc hcritical ha hδ hδ1 f hw p.1.property x
  rw [angular_deriv_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f p.1.property,hx] at h
  simpa only [filledCylinderWeightedHigherAngularFirstField_positive,abs_mul,abs_of_pos (Real.exp_pos _)] using h

end
end Steklov.Realization.Analytic
