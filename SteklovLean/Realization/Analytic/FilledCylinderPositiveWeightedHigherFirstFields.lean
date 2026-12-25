module

public import SteklovLean.Realization.Analytic.FilledCylinderPositiveHigherFirstFieldDerivatives
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedHigherFirstBounds
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedHigherHessians

@[expose] public section

/-! Actual complete weighted higher regularity for every c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_e21c9d83_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

def filledCylinderWeightedHigherRadialFirstField_positive (p : FilledCylinder a) : ℝ :=
  Real.exp (δ*p.1.val)*filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1.le f p.2 p.1.val

theorem filledCylinderWeightedHigherRadialFirstField_radial_positive (hw : zeroField a=c)
    {t : ℝ} (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun s => filledCylinderWeightedHigherRadialFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f (halfLineRetraction a s,θ))
      (δ*filledCylinderWeightedHigherRadialFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ)+
        values (filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
  have hu := hasDerivWithinAt_filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht θ
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  have hprod := he.mul hu
  have hp : HasDerivWithinAt (fun s => Real.exp (δ*s)*filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1.le f θ s)
      (δ*filledCylinderWeightedHigherRadialFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ)+
        values (filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    convert! hprod using 1
    rw [filledCylinderWeightedHigherRadialHessianSource_values_positive]
    dsimp [filledCylinderWeightedHigherRadialFirstField_positive]
    ring
  apply hp.congr
  · intro s hs
    change Real.exp (δ*(max a s))*filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1.le f θ (max a s)=_
    rw [max_eq_right hs]
  · change Real.exp (δ*(max a t))*filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1.le f θ (max a t)=_
    rw [max_eq_right ht]

theorem filledCylinderWeightedHigherRadialFirstField_angular_positive (hw : zeroField a=c)
    {t : ℝ} (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCylinderWeightedHigherRadialFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
      (values (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
        ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
  have h := (hasDerivAt_angular_filledCylinderHigherClosedRadialField_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht x).const_mul (Real.exp (δ*t))
  simpa only [filledCylinderWeightedHigherRadialFirstField_positive,filledCylinderWeightedHigherMixedHessianSource_values_positive] using! h

def filledCylinderWeightedHigherAngularFirstField_positive (p : FilledCylinder a) : ℝ :=
  Real.exp (δ*p.1.val)*filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1.le f p.2 p.1.val

theorem filledCylinderWeightedHigherAngularFirstField_radial_positive (hw : zeroField a=c)
    {t : ℝ} (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun s => filledCylinderWeightedHigherAngularFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f (halfLineRetraction a s,θ))
      (δ*filledCylinderWeightedHigherAngularFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ)+
        values (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
  have hu := hasDerivWithinAt_filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1 hw f ht θ
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  have hprod := he.mul hu
  have hp : HasDerivWithinAt (fun s => Real.exp (δ*s)*filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1.le f θ s)
      (δ*filledCylinderWeightedHigherAngularFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ)+
        values (filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    convert! hprod using 1
    rw [filledCylinderWeightedHigherMixedHessianSource_values_positive]
    dsimp [filledCylinderWeightedHigherAngularFirstField_positive]
    ring
  apply hp.congr
  · intro s hs
    change Real.exp (δ*(max a s))*filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1.le f θ (max a s)=_
    rw [max_eq_right hs]
  · change Real.exp (δ*(max a t))*filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1.le f θ (max a t)=_
    rw [max_eq_right ht]

theorem filledCylinderWeightedHigherAngularFirstField_angular_positive (hw : zeroField a=c)
    {t : ℝ} (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCylinderWeightedHigherAngularFirstField_positive hα hα1 hc hcritical ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
      (values (filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f)
        ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
  have h := (hasDerivAt_angular_filledCylinderHigherClosedAngularField_positive hα hα1 hc hcritical ha hδ hδ1 f ht x).const_mul (Real.exp (δ*t))
  simpa only [filledCylinderWeightedHigherAngularFirstField_positive,filledCylinderWeightedHigherAngularHessianSource_values_positive] using! h

theorem filledCylinderHigherWeightedSource_physical_values_positive (p : FilledCylinder a) :
    values (filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f) p=
      Real.exp (δ*p.1.val)*filledCylinderHigherPhysicalContinuation hα c d δ f p.2 p.1.val := by
  have hr : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  unfold filledCylinderHigherPhysicalContinuation filledCylinderWeightedContinuation
  rw [hr,← mul_assoc,← Real.exp_add,show δ*p.1.val+-δ*p.1.val=0 by ring,Real.exp_zero,one_mul]
  rfl


end
end Steklov.Realization.Analytic
