module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherFirstFieldDerivatives
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedHigherFirstBounds

@[expose] public section

/-! Actual weighted first fields, their genuine coordinate derivatives,
and original-source point bounds on the closed half-cylinder. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_567be734_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (f : FilledCylinderSource a α)

def filledCylinderWeightedHigherRadialFirstField (p : FilledCylinder a) : ℝ :=
  Real.exp (δ*p.1.val)*filledCylinderHigherClosedRadialField hα hα1 hc hd ha hδ hδ1.le f p.2 p.1.val

theorem filledCylinderWeightedHigherRadialFirstField_radial (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    {t : ℝ} (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun s => filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f (halfLineRetraction a s,θ))
      (δ*filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ)+
        values (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
  have hu := hasDerivWithinAt_filledCylinderHigherClosedRadialField hα hα1 hc hd ha hδ hδ1 hw hcritical f ht θ
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  have hprod := he.mul hu
  have hp : HasDerivWithinAt (fun s => Real.exp (δ*s)*filledCylinderHigherClosedRadialField hα hα1 hc hd ha hδ hδ1.le f θ s)
      (δ*filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ)+
        values (filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    convert! hprod using 1
    rw [filledCylinderWeightedHigherRadialHessianSource_values]
    dsimp [filledCylinderWeightedHigherRadialFirstField]
    ring
  apply hp.congr
  · intro s hs
    change Real.exp (δ*(max a s))*filledCylinderHigherClosedRadialField hα hα1 hc hd ha hδ hδ1.le f θ (max a s)=_
    rw [max_eq_right hs]
  · change Real.exp (δ*(max a t))*filledCylinderHigherClosedRadialField hα hα1 hc hd ha hδ hδ1.le f θ (max a t)=_
    rw [max_eq_right ht]

theorem filledCylinderWeightedHigherRadialFirstField_angular (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    {t : ℝ} (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
      (values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f)
        ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
  have h := (hasDerivAt_angular_filledCylinderHigherClosedRadialField hα hα1 hc hd ha hδ hδ1 hw hcritical f ht x).const_mul (Real.exp (δ*t))
  simpa only [filledCylinderWeightedHigherRadialFirstField,filledCylinderWeightedHigherMixedHessianSource_values] using! h

theorem filledCylinderWeightedHigherRadialFirstField_bound (hw : zeroField a=c) (hc1 : c≤4/5) (hcritical : d=1-2*c^2) (p : FilledCylinder a) :
    |filledCylinderWeightedHigherRadialFirstField hα hα1 hc hd ha hδ hδ1 f p|≤
      (2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherRadialConstant α δ)*‖f‖ := by
  have h := filledCylinderHigherPhysicalContinuation_weighted_radial_bound hα hα1 hc hd ha hδ hδ1 f hw hc1 hcritical p.1.property p.2
  rw [derivWithin_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1.le hw hcritical f p.1.property] at h
  simpa only [filledCylinderWeightedHigherRadialFirstField,abs_mul,abs_of_pos (Real.exp_pos _)] using h

def filledCylinderWeightedHigherAngularFirstField (p : FilledCylinder a) : ℝ :=
  Real.exp (δ*p.1.val)*filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1.le f p.2 p.1.val

theorem filledCylinderWeightedHigherAngularFirstField_radial (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    {t : ℝ} (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun s => filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f (halfLineRetraction a s,θ))
      (δ*filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ)+
        values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
  have hu := hasDerivWithinAt_filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1 hw hcritical f ht θ
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  have hprod := he.mul hu
  have hp : HasDerivWithinAt (fun s => Real.exp (δ*s)*filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1.le f θ s)
      (δ*filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),θ)+
        values (filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    convert! hprod using 1
    rw [filledCylinderWeightedHigherMixedHessianSource_values]
    dsimp [filledCylinderWeightedHigherAngularFirstField]
    ring
  apply hp.congr
  · intro s hs
    change Real.exp (δ*(max a s))*filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1.le f θ (max a s)=_
    rw [max_eq_right hs]
  · change Real.exp (δ*(max a t))*filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1.le f θ (max a t)=_
    rw [max_eq_right ht]

theorem filledCylinderWeightedHigherAngularFirstField_angular (hw : zeroField a=c) (hcritical : d=1-2*c^2)
    {t : ℝ} (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
      (values (filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f)
        ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
  have h := (hasDerivAt_angular_filledCylinderHigherClosedAngularField hα hα1 hc hd ha hδ hδ1 f ht x).const_mul (Real.exp (δ*t))
  simpa only [filledCylinderWeightedHigherAngularFirstField,filledCylinderWeightedHigherAngularHessianSource_values] using! h

theorem filledCylinderWeightedHigherAngularFirstField_bound (hw : zeroField a=c) (hc1 : c≤4/5) (hcritical : d=1-2*c^2) (p : FilledCylinder a) :
    |filledCylinderWeightedHigherAngularFirstField hα hα1 hc hd ha hδ hδ1 f p|≤
      (2*filledCylinderHigherHolderConstant α+filledCylinderWeightedHigherAngularConstant α δ)*‖f‖ := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective p.2
  have h := filledCylinderHigherPhysicalContinuation_weighted_angular_bound hα hα1 hc hd ha hδ hδ1 f hw hc1 hcritical p.1.property x
  rw [angular_deriv_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1.le hw hcritical f p.1.property,hx] at h
  simpa only [filledCylinderWeightedHigherAngularFirstField,abs_mul,abs_of_pos (Real.exp_pos _)] using h

end
end Steklov.Realization.Analytic
