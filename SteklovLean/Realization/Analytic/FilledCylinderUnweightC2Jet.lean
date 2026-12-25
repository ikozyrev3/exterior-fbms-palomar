module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.FilledCylinderMultipliers
public import SteklovLean.Realization.Analytic.Holder.SourceProduct

@[expose] public section

/-! Removing the exponential weight preserves the complete compatible C2
carrier, with all differentiated weight terms constructed explicitly. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

section
variable {a δ : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1)

def decayProduct (q : FilledCylinderSource a α) : FilledCylinderSource a α :=
  sourceProduct (filledCylinderDecayWeightSource hα1 ha hδ hδ1) q

theorem decayProduct_radial (q : FilledCylinderSource a α)
    (t : Ici a) (θ : AddCircle (2*Real.pi)) {D : ℝ}
    (hq : HasDerivWithinAt (fun s => values q (halfLineRetraction a s,θ)) D (Ici a) t.val) :
    HasDerivWithinAt (fun s => values (decayProduct hα1 ha hδ hδ1 q) (halfLineRetraction a s,θ))
      (Real.exp (-δ*t.val)*(D-δ*values q (t,θ))) (Ici a) t.val := by
  have he := ((Real.hasDerivAt_exp (-δ*t.val)).comp t.val
    ((hasDerivAt_id t.val).const_mul (-δ))).hasDerivWithinAt (s := Ici a)
  have hr : halfLineRetraction a t.val=t := Subtype.ext (halfLineRetraction_eq t.property)
  have hd := he.mul hq
  have hd' : HasDerivWithinAt
      (fun s => Real.exp (-δ*s)*values q (halfLineRetraction a s,θ))
      (Real.exp (-δ*t.val)*(D-δ*values q (t,θ))) (Ici a) t.val := by
    convert! hd using 1 <;> simp only [Function.comp_def,hr] <;> ring
  apply hd'.congr
  · intro s hs
    change Real.exp (-δ*(halfLineRetraction a s).val)*values q _ = _
    rw [halfLineRetraction_eq hs]
  · change Real.exp (-δ*(halfLineRetraction a t.val).val)*values q _ = _
    rw [halfLineRetraction_eq t.property]

theorem decayProduct_angular (q : FilledCylinderSource a α)
    (t : Ici a) (x : ℝ) {D : ℝ}
    (hq : HasDerivAt (fun y : ℝ => values q (t,(y : AddCircle (2*Real.pi)))) D x) :
    HasDerivAt (fun y : ℝ => values (decayProduct hα1 ha hδ hδ1 q)
      (t,(y : AddCircle (2*Real.pi)))) (Real.exp (-δ*t.val)*D) x :=
by
  change HasDerivAt (fun y : ℝ => Real.exp (-δ*t.val)*values q (t,(y : AddCircle (2*Real.pi)) ))
    (Real.exp (-δ*t.val)*D) x
  exact hq.const_mul _

def filledCylinderUnweightC2Coordinates (U : FilledC2HolderJet a α) : FilledC2HolderAmbient a α :=
  ![decayProduct hα1 ha hδ hδ1 (U.val 0),
    decayProduct hα1 ha hδ hδ1 (U.val 1-δ • U.val 0),
    decayProduct hα1 ha hδ hδ1 (U.val 2),
    decayProduct hα1 ha hδ hδ1 (U.val 3-(2*δ) • U.val 1+δ^2 • U.val 0),
    decayProduct hα1 ha hδ hδ1 (U.val 4-δ • U.val 2),
    decayProduct hα1 ha hδ hδ1 (U.val 5)]

def filledCylinderUnweightC2Jet (U : FilledC2HolderJet a α) : FilledC2HolderJet a α := by
  refine ⟨filledCylinderUnweightC2Coordinates hα1 ha hδ hδ1 U,?_⟩
  apply (mem_filledC2JetSubmodule_iff _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply filledRadialCompatible_of_hasDerivWithinAt
    intro t ht θ
    exact decayProduct_radial hα1 ha hδ hδ1 (U.val 0) ⟨t,ht⟩ θ
      (filledC2HolderJet_radial_derivative U 0 ⟨t,ht⟩ θ)
  · apply filledRadialCompatible_of_hasDerivWithinAt
    intro t ht θ
    have hd := decayProduct_radial hα1 ha hδ hδ1 (U.val 1-δ • U.val 0) ⟨t,ht⟩ θ
      ((filledC2HolderJet_radial_derivative U 1 ⟨t,ht⟩ θ).sub
        ((filledC2HolderJet_radial_derivative U 0 ⟨t,ht⟩ θ).const_mul δ))
    convert! hd using 1
    change Real.exp (-δ*t)*(values (U.val 3) (⟨t,ht⟩,θ)-
      (2*δ)*values (U.val 1) (⟨t,ht⟩,θ)+δ^2*values (U.val 0) (⟨t,ht⟩,θ))=
      Real.exp (-δ*t)*((values (U.val 3) (⟨t,ht⟩,θ)-δ*values (U.val 1) (⟨t,ht⟩,θ))-
        δ*(values (U.val 1) (⟨t,ht⟩,θ)-δ*values (U.val 0) (⟨t,ht⟩,θ)))
    ring
  · apply filledRadialCompatible_of_hasDerivWithinAt
    intro t ht θ
    exact decayProduct_radial hα1 ha hδ hδ1 (U.val 2) ⟨t,ht⟩ θ
      (filledC2HolderJet_radial_derivative U 2 ⟨t,ht⟩ θ)
  · apply filledAngularCompatible_of_hasDerivAt
    intro t x
    exact decayProduct_angular hα1 ha hδ hδ1 (U.val 0) t x
      (filledC2HolderJet_angular_derivative U 0 t x)
  · apply filledAngularCompatible_of_hasDerivAt
    intro t x
    exact decayProduct_angular hα1 ha hδ hδ1 (U.val 1-δ • U.val 0) t x
      ((filledC2HolderJet_angular_derivative U 1 t x).sub
        ((filledC2HolderJet_angular_derivative U 0 t x).const_mul δ))
  · apply filledAngularCompatible_of_hasDerivAt
    intro t x
    exact decayProduct_angular hα1 ha hδ hδ1 (U.val 2) t x
      (filledC2HolderJet_angular_derivative U 2 t x)

end
end Steklov.Realization.Analytic
