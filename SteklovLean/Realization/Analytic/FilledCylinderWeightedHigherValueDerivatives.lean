module

public import SteklovLean.Realization.Analytic.FilledCylinderWeightedHigherFirstSources

@[expose] public section

/-! Genuine derivatives of the actual weighted higher value, including
the exponential product term and the closed boundary. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_74a0cdeb_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (hw : zeroField a=c) (hc1 : c≤4/5)
    (hcritical : d=1-2*c^2) (f : FilledCylinderSource a α)

theorem filledCylinderHigherWeightedSource_physical_values (p : FilledCylinder a) :
    values (filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f) p=
      Real.exp (δ*p.1.val)*filledCylinderHigherPhysicalContinuation hα c d δ f p.2 p.1.val := by
  have hr : halfLineRetraction a p.1.val=p.1 := Subtype.ext (halfLineRetraction_eq p.1.property)
  unfold filledCylinderHigherPhysicalContinuation filledCylinderWeightedContinuation
  rw [hr,← mul_assoc,← Real.exp_add,show δ*p.1.val+-δ*p.1.val=0 by ring,Real.exp_zero,one_mul]
  rfl

theorem filledCylinderHigherWeightedSource_radial (t : ℝ) (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun s => values (filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f)
      (halfLineRetraction a s,θ))
      (values (δ • filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f+
        filledCylinderWeightedHigherRadialFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f)
        ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  have hu := hasDerivWithinAt_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1.le hw hcritical f ht θ
  have hprod := he.mul hu
  have hp : HasDerivWithinAt (fun s => Real.exp (δ*s)*filledCylinderHigherPhysicalContinuation hα c d δ f θ s)
      (values (δ • filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f+
        filledCylinderWeightedHigherRadialFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f)
        ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    convert! hprod using 1
    change δ*values (filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f) _+
      values (filledCylinderWeightedHigherRadialFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f) _=_
    rw [filledCylinderHigherWeightedSource_physical_values hα hα1 hc hd hδ hδ1 f,filledCylinderWeightedHigherRadialFirstSource_values]
    dsimp [filledCylinderWeightedHigherRadialFirstField]
    ring
  apply hp.congr
  · intro s hs
    rw [filledCylinderHigherWeightedSource_physical_values hα hα1 hc hd hδ hδ1 f]
    have hr : halfLineRetraction a s=(⟨s,hs⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hs)
    rw [hr]
  · rw [filledCylinderHigherWeightedSource_physical_values hα hα1 hc hd hδ hδ1 f]
    have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
    rw [hr]

theorem filledCylinderHigherWeightedSource_angular (t : ℝ) (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => values (filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f)
      ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
      (values (filledCylinderWeightedHigherAngularFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f)
        ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
  have h := (hasDerivAt_angular_filledCylinderHigherPhysicalContinuation hα hα1 hc hd ha hδ hδ1.le hw hcritical f ht x).const_mul (Real.exp (δ*t))
  have he : (fun y : ℝ => values (filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f)
      ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))=
      fun y : ℝ => Real.exp (δ*t)*filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t := by
    funext y
    exact filledCylinderHigherWeightedSource_physical_values hα hα1 hc hd hδ hδ1 f _
  rw [he,filledCylinderWeightedHigherAngularFirstSource_values]
  exact h
end
end Steklov.Realization.Analytic
