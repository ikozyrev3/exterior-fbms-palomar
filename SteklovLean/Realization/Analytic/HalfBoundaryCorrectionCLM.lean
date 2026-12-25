module

public import SteklovLean.Realization.Analytic.FilledPeriodizedCorrectionCLM
public import SteklovLean.Realization.Analytic.HalfBoundaryResidualCLM
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroExtension

@[expose] public section

/-! Actual boundary data -> residual -> weighted periodization -> filled
correction, as a composition of bounded linear maps on complete spaces. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_2344b853_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩
section
variable {d δ R : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val=filledDoublingA d)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1)

def halfBoundaryCompactResidualCLM : CircleMeanZeroC2Jet α →L[ℝ] CompactFourSource α :=
  (halfBoundaryResidualCLM hd0.le hd t θ0 hcentre hR hR1 hα hα1).codRestrict
    (compactFourSourceSubmodule α) (fun f ↦
      (halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f).2.2.2.1)

def halfBoundaryForcingCLM : CircleMeanZeroC2Jet α →L[ℝ]
    Source (FilledCylinder (filledDoublingA d)) α :=
  (filledPeriodizedForcingCLM (δ := δ) hd0.le hd hα1.le t θ0).comp
    (halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1)

def halfBoundaryCorrectionCLM : CircleMeanZeroC2Jet α →L[ℝ]
    ℝ×FilledC2HolderJet (filledDoublingA d) α :=
  (filledPeriodizedCorrectionCLM hd0 hd hα hα1 hδ hδ1 t θ0).comp
    (halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1)

theorem halfBoundaryCorrectionCLM_spec (f : CircleMeanZeroC2Jet α) :
    filledPeriodizedCorrectionSpec (δ := δ) hd0 hd hα1 t θ0
      (halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 f)
      (halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) :=
  filledPeriodizedCorrectionCLM_spec hd0 hd hα hα1 hδ hδ1 t θ0 _

def halfDataCorrectionCLM : HalfMeanZeroC2Jet α →L[ℝ]
    ℝ×FilledC2HolderJet (filledDoublingA d) α :=
  (halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1).comp
    (halfMeanZeroC2ExtensionCLM α)

theorem halfDataCorrectionCLM_spec (f : HalfMeanZeroC2Jet α) :
    filledPeriodizedCorrectionSpec (δ := δ) hd0 hd hα1 t θ0
      (halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 (halfMeanZeroC2ExtensionCLM α f))
      (halfDataCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) :=
  halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 _


end
end Steklov.Realization.Analytic
