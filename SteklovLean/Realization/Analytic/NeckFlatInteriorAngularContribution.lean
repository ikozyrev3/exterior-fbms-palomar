module

public import SteklovLean.Realization.Analytic.NeckHigherInteriorSecondRadial

@[expose] public section

/-! The actual flat source minus the reconstructed radial field has the required angular moments. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_0d092711_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalFlatInteriorAngularContribution {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (s : ℝ) : C(AddCircle (2*Real.pi),ℝ) :=
  globalSourceAngularSlice q s-globalFlatInteriorRadialContribution S q s


theorem higherFlatInteriorAngularContribution_moment {S δ s : ℝ}
    (hS : 1 ≤ S) (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (k : ℕ) :
    continuousAngularMomentCLM sine ((k+2 : ℕ) : ℤ)
      (globalFlatInteriorAngularContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
          (higherAngularFlatSource hS hα0 hα1 q)) s) =
      -((k+2 : ℕ) : ℝ)^2*angularParticularMode (show 0 ≤ S by linarith) q sine (k+2) s/2 := by
  have hsn : s ∈ Icc (-S) S := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hu := angularParticularMode_c2 (show 0 ≤ S by linarith) q sine (k+2) (by omega)
  have hrr := higherAngularHalfMode_second_eq_interiorContribution hS hδ hs hα0 hα1 q sine k
  rw [second_deriv_div_const_of_contDiff hu 2 s] at hrr
  have hsrc := higherFlatMomentSource_value hS hα0 hα1 q sine k ⟨s,hsn⟩
  have heq := angularParticularMode_equation (show 0 ≤ S by linarith) q sine (k+2) (by omega) ⟨s,hsn⟩
  unfold globalFlatInteriorAngularContribution
  rw [map_sub,← hrr]
  change higherFlatMomentSource hS hα0 hα1 q sine (k+2) s -
    deriv (deriv (angularParticularMode (show 0 ≤ S by linarith) q sine (k+2))) s/2 = _
  rw [hsrc]
  dsimp [modeJacobi] at heq
  dsimp only
  linarith only [heq]

theorem higherFlatInteriorAngularContribution_low_moment {S δ s : ℝ}
    (hS : 1 ≤ S) (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ))
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (q : AngularSource S α) (sine : Bool) (n : Fin 2) :
    continuousAngularMomentCLM sine (n.val : ℤ)
      (globalFlatInteriorAngularContribution S
        (neckGlobalSourceExtensionCLM (show 0 ≤ S by linarith) α
          (higherAngularFlatSource hS hα0 hα1 q)) s) = 0 := by
  unfold globalFlatInteriorAngularContribution
  rw [map_sub,higherFlatContinuedSource_low_moment hS hα0 hα1 q s sine n,
    higherFlatInteriorRadialContribution_low_moment hS hδ hs hα0 hα1 q sine n,sub_self]

end Steklov.Realization.Analytic.Neck
