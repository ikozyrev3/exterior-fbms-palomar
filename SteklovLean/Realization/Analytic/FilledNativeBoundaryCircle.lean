module

public import SteklovLean.Realization.Analytic.FilledBoundaryCircleJets
public import SteklovLean.Realization.Analytic.FilledNativeShiftedNeumannJet

@[expose] public section

/-! Boundary-cut traces of the actual native correction with its solved Robin condition. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_07bacf4a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ k R : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (hk : 0<k) (hklo : 1/2≤k) (hR : 0≤R) (hR1 : R≤1) (θ0 : ℝ)
local notation "J" => filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U
local notation "hB" => filledNativeCorrectionC2Jet_neumann hd0 hd hα1 hδ hδ1 C U hRobin

def filledNativeBoundaryCircleValueJet : CircleC2Jet α :=
  filledBoundaryCircleValueJet hk hklo hR hR1 θ0 hα hα1 J hB

def filledNativeBoundaryCircleNormalJet : CircleC1Jet α :=
  filledBoundaryCircleNormalJet hk hklo hR hR1 θ0 hα hα1 J hB

theorem filledNativeBoundaryCircleValueJet_reading (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    (filledNativeBoundaryCircleValueJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0).val.1 θ=
      filledNativeOmegaCorrection hd hα1 hδ hδ1 C U
        (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R) := by
  unfold filledNativeBoundaryCircleValueJet
  rw [filledBoundaryCircleValueJet_restrict hk hklo hR hR1 θ0 hα hα1 J hB θ hcos]
  have hp : filledDoublingA d≤(filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R).1 := by
    change filledDoublingA d≤filledDoublingA d+R*1*circleCosine (2*Real.pi) 1 θ/k
    rw [mul_one]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hR hcos) hk.le)
  simpa only [filledUnitCoordinateLift, zero_add] using
    (filledNativeCorrectionC2Jet_value hd0 hd hα1 hδ hδ1 C U _ hp)

theorem filledNativeBoundaryCircleNormalJet_reading (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    values (filledNativeBoundaryCircleNormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0).val.1 θ=
      (R/k)*(circleCosine (2*Real.pi) 1 θ*
        filledUnitCoordinateLift J 0 1 (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R)+
        circleSine (2*Real.pi) 1 θ*
        filledUnitCoordinateLift J 0 2 (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R)) :=
  filledBoundaryCircleNormalJet_restrict hk hklo hR hR1 θ0 hα hα1 J hB θ hcos

theorem filledNativeBoundaryCircleJets_pair_norm_le :
    ‖filledNativeBoundaryCircleValueJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0‖+
      ‖filledNativeBoundaryCircleNormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk hklo hR hR1 θ0‖≤
      320*filledPhysicalScaledPatchC2Norm d hk (filledDoublingA d+3,θ0) R
        (filledBoundaryCirclePatch d k θ0)
        (filledNativeShiftedNeumannJet hd0 hd hα hα1 hδ hδ1 C U hRobin 3) :=
  filledBoundaryCircleJets_pair_norm_le hk hklo hR hR1 θ0 hα hα1 J hB

end
end Steklov.Realization.Analytic
