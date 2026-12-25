module

public import SteklovLean.Realization.Analytic.FilledNativeHalfCutErrorJets
public import SteklovLean.Realization.Analytic.ReceivingNativeCircleJets

@[expose] public section

/-! Genuine compatible receiving HALF C2 value and C1 METRIC conormal
jets, retaining BOTH endpoints via actual solved Neumann reflection. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_8debca0a_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    (t1 : Ici (filledDoublingA d)) (θ1 : ℝ) (hS : 0≤S) (hS1 : S≤1)
local notation "k1" => filledDoublingScale d t1.val
local notation "hk1" => filledDoublingScale_pos hd0 hd t1.property
local notation "hklo" => le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0 hd t1.property)
local notation "VC" => filledNativeBoundaryCircleValueJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS hS1 θ1
local notation "W" => filledNativeBoundaryCircleNormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS hS1 θ1
local notation "D" => filledConormalMultiplierDifferenceC1Jet hd0 hd t1 hS hS1 hα1

def receivingNativeHalfConormalJet : HalfIntervalC1Jet α :=
  halfCircleC1RestrictionCLM α (circleC1JetProduct D W+W)

theorem receivingNativeHalfConormalJet_factor (x : NeckHalfAngle) :
    (receivingNativeHalfConormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin t1 θ1 hS hS1).val.1 x=
      (k1/filledDoublingScale d (filledPhysicalRadialCurve k1 (t1.val,θ1) (x.val : AddCircle (2*Real.pi)) S).1)*
        values (W).val.1 (x.val : AddCircle (2*Real.pi)) := by
  change (k1/filledDoublingScale d (t1.val+S*circleCosine (2*Real.pi) 1 (x.val : AddCircle (2*Real.pi))/k1)-1)*
    values (W).val.1 (x.val : AddCircle (2*Real.pi))+values (W).val.1 (x.val : AddCircle (2*Real.pi))=_
  change _=(k1/filledDoublingScale d (t1.val+S*1*circleCosine (2*Real.pi) 1 (x.val : AddCircle (2*Real.pi))/k1))*_
  simp only [mul_one]
  ring

theorem receivingNativeHalfConormalJet_norm_le :
    ‖receivingNativeHalfConormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin t1 θ1 hS hS1‖≤
      (256*(1+2*Real.exp 2)*S+1)*‖W‖ := by
  have hp := norm_circleC1JetProduct_le D W
  have hdif := norm_filledConormalMultiplierDifferenceC1Jet_le hd0 hd t1 hS hS1 hα1
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdif (by norm_num : (0 : ℝ)≤4)) (norm_nonneg W)
  exact (norm_halfCircleC1RestrictionCLM_apply_le α _).trans
    ((norm_add_le (circleC1JetProduct D W) W).trans
      ((add_le_add (hp.trans hm) (le_refl ‖W‖)).trans_eq (by ring)))

theorem receivingNativeHalfJets_pair_norm_le :
    ‖filledNativeHalfCutValueErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS hS1 θ1‖+
      ‖receivingNativeHalfConormalJet hd0 hd hα hα1 hδ hδ1 C U hRobin t1 θ1 hS hS1‖≤
      receivingValueConormalTraceFactor*filledPhysicalScaledPatchC2Norm d hk1 (filledDoublingA d+3,θ1) S
        (filledBoundaryCirclePatch d k1 θ1)
        (filledNativeShiftedNeumannJet hd0 hd hα hα1 hδ hδ1 C U hRobin 3) := by
  have hV : ‖filledNativeHalfCutValueErrorJet hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS hS1 θ1‖≤‖VC‖ := by
    unfold filledNativeHalfCutValueErrorJet
    rw [norm_neg]
    exact norm_halfCircleC2RestrictionCLM_apply_le α VC
  have hE := receivingNativeHalfConormalJet_norm_le hd0 hd hα hα1 hδ hδ1 C U hRobin t1 θ1 hS hS1
  have hpair := filledNativeBoundaryCircleJets_pair_norm_le hd0 hd hα hα1 hδ hδ1 C U hRobin hk1 hklo hS hS1 θ1
  calc
    _ ≤ ‖VC‖+(256*(1+2*Real.exp 2)*S+1)*‖W‖ := add_le_add hV hE
    _ ≤ (1+256*(1+2*Real.exp 2))*(‖VC‖+‖W‖) := by
      have hm := mul_le_mul_of_nonneg_right hS1
        (mul_nonneg (by positivity : (0 : ℝ)≤256*(1+2*Real.exp 2)) (norm_nonneg W))
      have hv := mul_nonneg (by positivity : (0 : ℝ)≤256*(1+2*Real.exp 2)) (norm_nonneg VC)
      nlinarith only [hm,hv]
    _ ≤ (1+256*(1+2*Real.exp 2))*(320*_) := mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = _ := by unfold receivingValueConormalTraceFactor; ring

end
end Steklov.Realization.Analytic
