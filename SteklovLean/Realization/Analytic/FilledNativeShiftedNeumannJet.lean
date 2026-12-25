module

public import SteklovLean.Realization.Analytic.FilledNativeNeumannJet
public import SteklovLean.Realization.Analytic.FilledShiftedNeumannJet

@[expose] public section

/-! The SAME native correction's shifted reflected compatible jet, with
exact field identity and original-end restriction including the boundary. -/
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

def filledNativeShiftedNeumannJet (ℓ : ℝ) : FilledC2HolderJet (filledDoublingA d) α :=
  filledShiftedNeumannJet hα J hB ℓ


theorem norm_filledNativeShiftedNeumannJet_le (ℓ : ℝ) :
    ‖filledNativeShiftedNeumannJet hd0 hd hα hα1 hδ hδ1 C U hRobin ℓ‖≤
      16*filledOmegaC2JetBound*(|C|+16*‖U‖) :=
  (norm_filledShiftedNeumannJet_le hα J hB ℓ).trans
    ((mul_le_mul_of_nonneg_left (norm_filledNativeCorrectionC2Jet_le hd0 hd hα1 hδ hδ1 C U)
      (by norm_num : (0 : ℝ)≤2)).trans_eq (by ring))


end
end Steklov.Realization.Analytic
