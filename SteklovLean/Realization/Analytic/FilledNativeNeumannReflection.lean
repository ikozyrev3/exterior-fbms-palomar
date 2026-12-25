module

public import SteklovLean.Realization.Analytic.FilledNativeNeumannJet
public import SteklovLean.Realization.Analytic.FilledReflectedFrechetRegularity

@[expose] public section

/-! Genuine C2 even reflection of the SAME native Neumann correction,
with all reflected first/second coordinates and explicit uniform bounds. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

section
variable {d δ : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)

local notation "J" => filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U
local notation "hB" => filledNativeCorrectionC2Jet_neumann hd0 hd hα1 hδ hδ1 C U hRobin

def filledNativeNeumannReflectedField (p : ℝ×ℝ) : ℝ :=
  filledReflectedCoordinateLift hα J hB 0 0 p


theorem filledNativeNeumannReflectedField_restrict (p : ℝ×ℝ) (hp : filledDoublingA d≤p.1) :
    filledNativeNeumannReflectedField hd0 hd hα hα1 hδ hδ1 C U hRobin p=
      filledNativeOmegaCorrection hd hα1 hδ hδ1 C U p := by
  let t : Ici (filledDoublingA d) := ⟨p.1,hp⟩
  have he := filledNeumannReflectedCoordinates_restrict hα J hB 0 t (p.2 : AddCircle (2*Real.pi))
  have hr : halfLineRetraction (filledDoublingA d) p.1=t := Subtype.ext (halfLineRetraction_eq hp)
  change values (filledNeumannReflectedCoordinates hα J hB 0) (p.1,((0+p.2 : ℝ) : AddCircle (2*Real.pi)))=_
  rw [zero_add,he]
  have hn := filledNativeCorrectionC2Jet_value hd0 hd hα1 hδ hδ1 C U p hp
  rw [hr] at hn
  exact hn


end
end Steklov.Realization.Analytic
