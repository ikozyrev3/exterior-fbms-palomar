module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Snowflaking
public import SteklovLean.Realization.Analytic.FilledDoublingParameters
public import SteklovLean.Realization.Analytic.NeckHalfAbsDerivativeEquiv

@[expose] public section

/-! The actual normal trace of the one-cut lift after its nonconstant value
trace is corrected. Its error includes both the geometric correction and
the change from prescribed to preconditioned data. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_31671680_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hcentre : t.val=filledDoublingA d)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (hδ : 0<δ) (hδ1 : δ<1) (ht : t.val≤filledDoublingT d+L)

/-- Restrict the genuine `|∂φ|` principal normal to the receiving half-cut. -/
def halfDataPrincipalNormalCLM : HalfMeanZeroC2Jet α →L[ℝ] HalfIntervalC1Jet α :=
  (halfCircleC1RestrictionCLM α).comp
    ((circleMeanZeroC1Submodule α).subtypeL.comp
      ((halfMeanZeroC1ExtensionCLM hα hα1.le).comp
        (halfMeanZeroAbsDerivativeCLM hα hα1)))


theorem halfDataPrincipalNormalCLM_value (f : HalfMeanZeroC2Jet α) (x : NeckHalfAngle) :
    (halfDataPrincipalNormalCLM hα hα1 f).val.1 x =
      values (poissonNormalHolderCLM hα hα1 (halfMeanZeroC2ExtensionCLM α f).val).val.1
        (x.val : AddCircle (2*Real.pi)) := by
  have hext := halfMeanZeroAbsDerivativeCLM_extension hα hα1 f
  have hpoisson := DFunLike.congr_fun
    (meanZeroAbsDerivativeCLM_eq_poissonNormal hα hα1) (halfMeanZeroC2ExtensionCLM α f)
  let read : CircleMeanZeroC1Jet α → ℝ := fun z =>
    (halfCircleC1RestrictionCLM α ((circleMeanZeroC1Submodule α).subtypeL z)).val.1 x
  have hrestriction := halfCircleC1RestrictionCLM_value α
    ((circleMeanZeroC1Submodule α).subtypeL
      (meanZeroPoissonNormalCLM hα hα1 (halfMeanZeroC2ExtensionCLM α f))) x
  have h1 := congrArg read hext
  have h2 := congrArg read hpoisson
  change read (halfMeanZeroC1ExtensionCLM hα hα1.le
      (halfMeanZeroAbsDerivativeCLM hα hα1 f)) = _
  exact h1.trans (h2.trans hrestriction)

set_option maxHeartbeats 1000000


set_option maxHeartbeats 200000


end
end Steklov.Realization.Analytic
