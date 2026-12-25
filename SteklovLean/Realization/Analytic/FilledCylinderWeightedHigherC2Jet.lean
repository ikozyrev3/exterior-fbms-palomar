module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.FilledCylinderWeightedHigherValueDerivatives

@[expose] public section

/-! The concrete weighted higher Green solution as a complete compatible
C2,alpha jet. Every weight product term is included. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_007551c5_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
section
variable {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ<1) (hw : zeroField a=c) (hc1 : c≤4/5)
    (hcritical : d=1-2*c^2) (f : FilledCylinderSource a α)

def filledCylinderWeightedHigherCoordinates : FilledC2HolderAmbient a α :=
  ![filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f,δ • (filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f)+(filledCylinderWeightedHigherRadialFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f),filledCylinderWeightedHigherAngularFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f,
    δ^2 • (filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f)+(2*δ) • (filledCylinderWeightedHigherRadialFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f)+(filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f),δ • (filledCylinderWeightedHigherAngularFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f)+(filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f),filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f]

def filledCylinderWeightedHigherC2Jet : FilledC2HolderJet a α := by
  let V := filledCylinderHigherWeightedSource hα hα1.le hc hd hδ hδ1.le f
  let R := filledCylinderWeightedHigherRadialFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f
  let A := filledCylinderWeightedHigherAngularFirstSource hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f
  let RR := filledCylinderWeightedHigherRadialHessianSource hα hα1 hc hd ha hδ hδ1 f
  let RA := filledCylinderWeightedHigherMixedHessianSource hα hα1 hc hd ha hδ hδ1 f
  let AA := filledCylinderWeightedHigherAngularHessianSource hα hα1 hc hd ha hδ hδ1 f
  refine ⟨filledCylinderWeightedHigherCoordinates hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f,?_⟩
  apply (mem_filledC2JetSubmodule_iff _).mpr
  change (V,δ • V+R)∈filledRadialCompatibleSubmodule a α ∧
    (δ • V+R,δ^2 • V+(2*δ) • R+RR)∈filledRadialCompatibleSubmodule a α ∧
    (A,δ • A+RA)∈filledRadialCompatibleSubmodule a α ∧
    (V,A)∈filledAngularCompatibleSubmodule a α ∧
    (δ • V+R,δ • A+RA)∈filledAngularCompatibleSubmodule a α ∧
    (A,AA)∈filledAngularCompatibleSubmodule a α
  have hVR (t : ℝ) (ht : a≤t) (θ : AddCircle (2*Real.pi)) :=
    filledCylinderHigherWeightedSource_radial hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f t ht θ
  have hVA (t : ℝ) (ht : a≤t) (x : ℝ) :=
    filledCylinderHigherWeightedSource_angular hα hα1 hc hd ha hδ hδ1 hw hc1 hcritical f t ht x
  have hRR (t : ℝ) (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
      HasDerivWithinAt (fun s => values R (halfLineRetraction a s,θ))
        (δ*values R ((⟨t,ht⟩ : Ici a),θ)+values RR ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    simpa only [R,RR,filledCylinderWeightedHigherRadialFirstSource_values] using!
      filledCylinderWeightedHigherRadialFirstField_radial hα hα1 hc hd ha hδ hδ1 f hw hcritical ht θ
  have hAR (t : ℝ) (ht : a≤t) (θ : AddCircle (2*Real.pi)) :
      HasDerivWithinAt (fun s => values A (halfLineRetraction a s,θ))
        (values (δ • A+RA) ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t := by
    simpa only [A,RA,filledCylinderWeightedHigherAngularFirstSource_values] using!
      filledCylinderWeightedHigherAngularFirstField_radial hα hα1 hc hd ha hδ hδ1 f hw hcritical ht θ
  have hRA (t : ℝ) (ht : a≤t) (x : ℝ) :
      HasDerivAt (fun y : ℝ => values R ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
        (values RA ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
    simpa only [R,RA,filledCylinderWeightedHigherRadialFirstSource_values] using!
      filledCylinderWeightedHigherRadialFirstField_angular hα hα1 hc hd ha hδ hδ1 f hw hcritical ht x
  have hAA (t : ℝ) (ht : a≤t) (x : ℝ) :
      HasDerivAt (fun y : ℝ => values A ((⟨t,ht⟩ : Ici a),(y : AddCircle (2*Real.pi))))
        (values AA ((⟨t,ht⟩ : Ici a),(x : AddCircle (2*Real.pi)))) x := by
    simpa only [A,AA,filledCylinderWeightedHigherAngularFirstSource_values] using!
      filledCylinderWeightedHigherAngularFirstField_angular hα hα1 hc hd ha hδ hδ1 f hw hcritical ht x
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
