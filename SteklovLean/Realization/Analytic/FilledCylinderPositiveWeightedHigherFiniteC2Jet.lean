module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.FilledCylinderPositiveWeightedHigherFiniteFirstSources

@[expose] public section

/-! Actual complete weighted higher regularity for every c>0. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_89c4e2d7_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 0<c) (hcritical : d=1-2*c^2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (hw : zeroField a=c)
     (f : FilledCylinderSource a α)

theorem filledCylinderHigherWeightedSource_finite_radial_positive (t : ℝ) (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun s => values (filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f)
      (halfLineRetraction a s,θ))
      (values (δ • filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f+
        filledCylinderWeightedHigherRadialFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f)
        ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  have hu := hasDerivWithinAt_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f ht θ
  have hprod := he.mul hu
  have hp : HasDerivWithinAt (fun s => Real.exp (δ*s)*filledCylinderHigherPhysicalContinuation hα c d δ f θ s)
      (values (δ • filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f+
        filledCylinderWeightedHigherRadialFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f)
        ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    convert! hprod using 1
    change δ*values (filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f) _+
      values (filledCylinderWeightedHigherRadialFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f) _=_
    rw [filledCylinderHigherWeightedSource_physical_values_positive hα hα1 hc hcritical hδ hδ1 f,filledCylinderWeightedHigherRadialFiniteFirstSource_values_positive]
    dsimp [filledCylinderWeightedHigherRadialFirstField_positive]
    ring
  apply hp.congr
  · intro s hs
    rw [filledCylinderHigherWeightedSource_physical_values_positive hα hα1 hc hcritical hδ hδ1 f]
    have hr : halfLineRetraction a s=(⟨s,hs⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hs)
    rw [hr]
  · rw [filledCylinderHigherWeightedSource_physical_values_positive hα hα1 hc hcritical hδ hδ1 f]
    have hr : halfLineRetraction a t=(⟨t,ht⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ht)
    rw [hr]

theorem filledCylinderHigherWeightedSource_finite_angular_positive (t : ℝ) (ht : a≤t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => values (filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f)
      ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
      (values (filledCylinderWeightedHigherAngularFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f)
        ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
  have h := (hasDerivAt_angular_filledCylinderHigherPhysicalContinuation_positive hα hα1 hc hcritical ha hδ hδ1.le hw f ht x).const_mul (Real.exp (δ*t))
  have he : (fun y : ℝ => values (filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f)
      ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))=
      fun y : ℝ => Real.exp (δ*t)*filledCylinderHigherPhysicalContinuation hα c d δ f (y : AddCircle (2*Real.pi)) t := by
    funext y
    exact filledCylinderHigherWeightedSource_physical_values_positive hα hα1 hc hcritical hδ hδ1 f _
  rw [he,filledCylinderWeightedHigherAngularFiniteFirstSource_values_positive]
  exact h
def filledCylinderWeightedHigherFiniteCoordinates_positive : FilledC2HolderAmbient a α :=
  ![filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f,δ • (filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f)+(filledCylinderWeightedHigherRadialFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f),filledCylinderWeightedHigherAngularFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f,
    δ^2 • (filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f)+(2*δ) • (filledCylinderWeightedHigherRadialFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f)+(filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f),δ • (filledCylinderWeightedHigherAngularFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f)+(filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f),filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f]

def filledCylinderWeightedHigherFiniteC2Jet_positive : FilledC2HolderJet a α := by
  let V := filledCylinderHigherWeightedSource_positive hα hα1.le hc hcritical hδ hδ1.le f
  let R := filledCylinderWeightedHigherRadialFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f
  let A := filledCylinderWeightedHigherAngularFiniteFirstSource_positive hα hα1 hc hcritical ha hδ hδ1 hw f
  let RR := filledCylinderWeightedHigherRadialHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f
  let RA := filledCylinderWeightedHigherMixedHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f
  let AA := filledCylinderWeightedHigherAngularHessianSource_positive hα hα1 hc hcritical ha hδ hδ1 f
  refine ⟨filledCylinderWeightedHigherFiniteCoordinates_positive hα hα1 hc hcritical ha hδ hδ1 hw f,?_⟩
  apply (mem_filledC2JetSubmodule_iff _).mpr
  change (V,δ • V+R)∈filledRadialCompatibleSubmodule a α ∧
    (δ • V+R,δ^2 • V+(2*δ) • R+RR)∈filledRadialCompatibleSubmodule a α ∧
    (A,δ • A+RA)∈filledRadialCompatibleSubmodule a α ∧
    (V,A)∈filledAngularCompatibleSubmodule a α ∧
    (δ • V+R,δ • A+RA)∈filledAngularCompatibleSubmodule a α ∧
    (A,AA)∈filledAngularCompatibleSubmodule a α
  have hVR (t : ℝ) (ht : a≤t) (θ : AddCircle (2*Real.pi)) :=
    filledCylinderHigherWeightedSource_finite_radial_positive hα hα1 hc hcritical ha hδ hδ1 hw f t ht θ
  have hVA (t : ℝ) (ht : a≤t) (x : ℝ) :=
    filledCylinderHigherWeightedSource_finite_angular_positive hα hα1 hc hcritical ha hδ hδ1 hw f t ht x
  have hRR (t : ℝ) (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
      HasDerivWithinAt (fun s => values R (halfLineRetraction a s,θ))
        (δ*values R ((⟨t,ht⟩ : Ici a),θ)+values RR ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    simpa only [R,RR,filledCylinderWeightedHigherRadialFiniteFirstSource_values_positive] using!
      filledCylinderWeightedHigherRadialFirstField_radial_positive hα hα1 hc hcritical ha hδ hδ1 f hw ht θ
  have hAR (t : ℝ) (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
      HasDerivWithinAt (fun s => values A (halfLineRetraction a s,θ))
        (values (δ • A+RA) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    simpa only [A,RA,filledCylinderWeightedHigherAngularFiniteFirstSource_values_positive] using!
      filledCylinderWeightedHigherAngularFirstField_radial_positive hα hα1 hc hcritical ha hδ hδ1 f hw ht θ
  have hRA (t : ℝ) (ht : a≤t) (x : ℝ) :
      HasDerivAt (fun y : ℝ => values R ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
        (values RA ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
    simpa only [R,RA,filledCylinderWeightedHigherRadialFiniteFirstSource_values_positive] using!
      filledCylinderWeightedHigherRadialFirstField_angular_positive hα hα1 hc hcritical ha hδ hδ1 f hw ht x
  have hAA (t : ℝ) (ht : a≤t) (x : ℝ) :
      HasDerivAt (fun y : ℝ => values A ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
        (values AA ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
    simpa only [A,AA,filledCylinderWeightedHigherAngularFiniteFirstSource_values_positive] using!
      filledCylinderWeightedHigherAngularFirstField_angular_positive hα hα1 hc hcritical ha hδ hδ1 f hw ht x
  refine ⟨filledRadialCompatible_of_hasDerivWithinAt _ _ hVR,?_,
    filledRadialCompatible_of_hasDerivWithinAt _ _ hAR,
    filledAngularCompatible_of_hasDerivAt _ _ (fun t x => hVA t.val t.property x),?_,
    filledAngularCompatible_of_hasDerivAt _ _ (fun t x => hAA t.val t.property x)⟩
  · apply filledRadialCompatible_of_hasDerivWithinAt
    intro t ht θ
    have h := ((hVR t ht θ).const_mul δ).add (hRR t ht θ)
    change HasDerivWithinAt (fun s => δ*values V (halfLineRetraction a s,θ)+values R (halfLineRetraction a s,θ))
      (δ^2*values V ((⟨t,ht⟩ : Ici a),θ)+(2*δ)*values R ((⟨t,ht⟩ : Ici a),θ)+values RR ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t
    change HasDerivWithinAt (fun s => δ*values V (halfLineRetraction a s,θ)+values R (halfLineRetraction a s,θ))
      (δ*(δ*values V ((⟨t,ht⟩ : Ici a),θ)+values R ((⟨t,ht⟩ : Ici a),θ))+
        (δ*values R ((⟨t,ht⟩ : Ici a),θ)+values RR ((⟨t,ht⟩ : Ici a),θ))) (Ici a) t at h
    convert! h using 1 <;> ring
  · apply filledAngularCompatible_of_hasDerivAt
    intro t x
    have h := ((hVA t.val t.property x).const_mul δ).add (hRA t.val t.property x)
    simpa only [V,R,A,RA,Pi.add_apply] using! h


end
end Steklov.Realization.Analytic
