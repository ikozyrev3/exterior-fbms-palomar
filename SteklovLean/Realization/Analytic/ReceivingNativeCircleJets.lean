module

public import SteklovLean.Realization.Analytic.FilledConormalMultiplierC1Jet
public import SteklovLean.Realization.Analytic.FilledNativeCircleValueIdentity
public import SteklovLean.Realization.Analytic.Holder.CircleC1Product

@[expose] public section

/-! Actual compatible receiving-circle C2 VALUE and C1 METRIC CONORMAL
jets of the negative native correction. Source and receiver are distinct;
all full-circle interior hypotheses and true receiving scale are explicit. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_b75bc699_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def receivingValueConormalTraceFactor : ℝ := 320*(1+256*(1+2*Real.exp 2))

theorem receivingValueConormalTraceFactor_pos : 0<receivingValueConormalTraceFactor := by
  unfold receivingValueConormalTraceFactor
  positivity

section
variable {d δ S : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (hα1 : (α : ℝ)≤1) (hδ : 0≤δ) (hδ1 : δ≤1)
    (t1 : Ici (filledDoublingA d)) (θ1 C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α)
    (hS : 0≤S) (hS1 : S≤1)
local notation "k1" => filledDoublingScale d t1.val
local notation "hk1" => filledDoublingScale_pos hd0 hd t1.property
variable (Z : Set (filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val,θ1)))
    (hcircle : ∀ θ, holePolarPoint S 1 θ∈filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val,θ1))
    (hCZ : ∀ θ, (⟨holePolarPoint S 1 θ,hcircle θ⟩ : filledDoublingComplexEndDomain d (filledDoublingScale d t1.val) (t1.val,θ1))∈Z)
    (hinterior : ∀ θ, filledDoublingA d<(filledPhysicalRadialCurve (filledDoublingScale d t1.val) (t1.val,θ1) θ S).1)
local notation "J" => filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U
local notation "W" => filledPhysicalCircleNormalJet hk1 hS (t1.val,θ1) hα1 Z hcircle hCZ J hinterior
local notation "D" => filledConormalMultiplierDifferenceC1Jet hd0 hd t1 hS hS1 hα1

def receivingNativeCircleValueJet : CircleC2Jet α :=
  -filledPhysicalCircleValueJet hk1 hS (t1.val,θ1) hα1 Z hcircle hCZ J hinterior

def receivingNativeCircleConormalJet : CircleC1Jet α := circleC1JetProduct D W+W

theorem receivingNativeCircleValueJet_reading (θ : AddCircle (2*Real.pi)) :
    (receivingNativeCircleValueJet hd0 hd hα1 hδ hδ1 t1 θ1 C U hS Z hcircle hCZ hinterior).val.1 θ=
      -filledNativeQuotientCorrection hd hα1 hδ hδ1 C U
        (filledDoublingPhysicalEndCylinderMap d k1 (t1.val,θ1) ⟨holePolarPoint S 1 θ,hcircle θ⟩) := by
  change -((filledPhysicalCircleValueJet hk1 hS (t1.val,θ1) hα1 Z hcircle hCZ J hinterior).val.1 θ)=_
  exact congrArg (fun v : ℝ => -v)
    (filledNativeCircleValueJet_value hd0 hd hα1 hδ hδ1 t1 θ1 C U hS Z hcircle hCZ hinterior θ)

theorem receivingNativeCircleConormalJet_factor (θ : AddCircle (2*Real.pi)) :
    values (receivingNativeCircleConormalJet hd0 hd hα1 hδ hδ1 t1 θ1 C U hS hS1 Z hcircle hCZ hinterior).val.1 θ=
      (k1/filledDoublingScale d (filledPhysicalRadialCurve k1 (t1.val,θ1) θ S).1)*values (W).val.1 θ := by
  change (k1/filledDoublingScale d (t1.val+S*circleCosine (2*Real.pi) 1 θ/k1)-1)*values (W).val.1 θ+
    values (W).val.1 θ=_
  change _=(k1/filledDoublingScale d (t1.val+S*1*circleCosine (2*Real.pi) 1 θ/k1))*values (W).val.1 θ
  simp only [mul_one]
  ring

theorem receivingNativeCircleConormalJet_norm_le :
    ‖receivingNativeCircleConormalJet hd0 hd hα1 hδ hδ1 t1 θ1 C U hS hS1 Z hcircle hCZ hinterior‖≤
      (256*(1+2*Real.exp 2)*S+1)*‖W‖ := by
  have hb := norm_circleC1JetProduct_le D W
  have hdif := norm_filledConormalMultiplierDifferenceC1Jet_le hd0 hd t1 hS hS1 hα1
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdif (by norm_num : (0 : ℝ)≤4)) (norm_nonneg W)
  exact (norm_add_le (circleC1JetProduct D W) W).trans
    ((add_le_add (hb.trans hm) (le_refl ‖W‖)).trans_eq (by ring))

theorem receivingNativeCircleJets_pair_norm_le :
    ‖receivingNativeCircleValueJet hd0 hd hα1 hδ hδ1 t1 θ1 C U hS Z hcircle hCZ hinterior‖+
      ‖receivingNativeCircleConormalJet hd0 hd hα1 hδ hδ1 t1 θ1 C U hS hS1 Z hcircle hCZ hinterior‖≤
      receivingValueConormalTraceFactor*filledPhysicalScaledPatchC2Norm d hk1 (t1.val,θ1) S Z J := by
  let V := filledPhysicalCircleValueJet hk1 hS (t1.val,θ1) hα1 Z hcircle hCZ J hinterior
  have hpair := filledPhysicalCircleTrace_pair_norm_le d hk1 hS (t1.val,θ1) hα1 Z hcircle hCZ J hinterior
  have he := receivingNativeCircleConormalJet_norm_le hd0 hd hα1 hδ hδ1 t1 θ1 C U hS hS1 Z hcircle hCZ hinterior
  change ‖-V‖+_≤_
  rw [norm_neg]
  calc
    _ ≤ ‖V‖+(256*(1+2*Real.exp 2)*S+1)*‖W‖ := add_le_add (le_refl _) he
    _ ≤ (1+256*(1+2*Real.exp 2))*(‖V‖+‖W‖) := by
      have hmul := mul_le_mul_of_nonneg_right hS1
        (mul_nonneg (by positivity : (0 : ℝ)≤256*(1+2*Real.exp 2)) (norm_nonneg W))
      have hV := mul_nonneg (by positivity : (0 : ℝ)≤256*(1+2*Real.exp 2)) (norm_nonneg V)
      nlinarith only [hmul,hV]
    _ ≤ (1+256*(1+2*Real.exp 2))*(320*filledPhysicalScaledPatchC2Norm d hk1 (t1.val,θ1) S Z J) :=
      mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = _ := by unfold receivingValueConormalTraceFactor; ring

end
end Steklov.Realization.Analytic
