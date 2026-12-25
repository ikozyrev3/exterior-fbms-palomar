module

public import SteklovLean.Realization.Analytic.FilledNativeHalfCutErrorJets
public import SteklovLean.Realization.Analytic.HalfBoundaryLiftLinearMap

@[expose] public section

/-! Compatible C2/C1 half trace errors of the SAME canonical linear lift.
Their norm uses original half data with its explicit even-extension factor. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_f48e1324_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val=filledDoublingA d)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1)
local notation "U" => halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1
local notation "hk" => filledDoublingScale_pos hd0.le hd t.property
local notation "hklo" => le_trans (filledDoublingC_lower hd) (filledDoublingScale_lower hd0.le hd t.property)

def halfBoundaryTraceErrorJets (f : CircleMeanZeroC2Jet α) : HalfIntervalC2Jet α×HalfIntervalC1Jet α :=
  (filledNativeHalfCutValueErrorJet hd0.le hd hα hα1.le hδ.le hδ1.le
      (U f).1 (U f).2 ((halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).2.1) hk hklo hR.le hR1 θ0,
    filledNativeHalfCutNormalErrorJet hd0.le hd hα hα1.le hδ.le hδ1.le
      (U f).1 (U f).2 ((halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).2.1) hk hklo hR.le hR1 θ0)

local notation "E" => halfBoundaryTraceErrorJets hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1


theorem halfBoundaryTraceErrorJets_value (f : CircleMeanZeroC2Jet α) (x : NeckHalfAngle) :
    let hend := holePolarPoint_half_mem_end hk hR.le (t.val,θ0) hcentre x
    let p := filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t.val) (t.val,θ0)
      ⟨holePolarPoint R 1 (x.val : AddCircle (2*Real.pi)),hend⟩
    halfBoundaryLiftLinearMap hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f p-
      f.val.val.1 (x.val : AddCircle (2*Real.pi))=(E f).1.val.1 x :=
  filledHalfLift_half_value_error_is_jet hd0.le hd hα hα1 hδ.le hδ1.le (U f).1 (U f).2
    ((halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).2.1) t hcentre θ0 hR hR1 f.val x


def halfDataTraceErrorJets (f : HalfMeanZeroC2Jet α) : HalfIntervalC2Jet α×HalfIntervalC1Jet α :=
  E (halfMeanZeroC2ExtensionCLM α f)


end
end Steklov.Realization.Analytic
