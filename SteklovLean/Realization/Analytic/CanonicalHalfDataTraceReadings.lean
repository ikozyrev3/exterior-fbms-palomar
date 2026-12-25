module

public import SteklovLean.Realization.Analytic.CanonicalHalfTraceErrors
public import SteklovLean.Realization.Analytic.HalfDataTraceErrorNormBounds

@[expose] public section

/-! Exact original-half-data trace readings for the canonical linear lift,
including endpoints. The normal reading is the TRUE one-sided derivative. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_ee3efb96_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val=filledDoublingA d)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1)
local notation "E" => halfDataTraceErrorJets hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1
local notation "hk" => filledDoublingScale_pos hd0.le hd t.property

theorem halfDataTraceErrorJets_value (f : HalfMeanZeroC2Jet α) (x : NeckHalfAngle) :
    let hend := holePolarPoint_half_mem_end hk hR.le (t.val,θ0) hcentre x
    let p := filledDoublingPhysicalEndCylinderMap d (filledDoublingScale d t.val) (t.val,θ0)
      ⟨holePolarPoint R 1 (x.val : AddCircle (2*Real.pi)),hend⟩
    halfDataLiftLinearMap hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f p-
      f.val.val.val.1 x=(E f).1.val.1 x := by
  exact halfData_value_error_eq_of_circle_error f x
    (halfBoundaryTraceErrorJets_value hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1
      (halfMeanZeroC2ExtensionCLM α f) x)


end
end Steklov.Realization.Analytic
