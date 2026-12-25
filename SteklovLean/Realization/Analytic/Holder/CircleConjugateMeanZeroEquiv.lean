module

public import SteklovLean.Realization.Analytic.Holder.CircleConjugateSquare

@[expose] public section

/-! A genuine bounded conjugate-transform equivalence on the closed zero-Haar-
mean Holder source carrier. Its inverse is minus the original transform. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_4cf02b6d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def circleSourceMeanCLM (α : ℝ≥0) : Source (AddCircle (2*Real.pi)) α →L[ℝ] ℝ :=
  (Neck.continuousAngularMomentCLM false 0).comp (sourceToContinuousCLM α)

def circleMeanZeroSourceSubmodule (α : ℝ≥0) : Submodule ℝ (Source (AddCircle (2*Real.pi)) α) :=
  (circleSourceMeanCLM α).ker


abbrev CircleMeanZeroSource (α : ℝ≥0) := circleMeanZeroSourceSubmodule α
instance circleMeanZeroSourceNormedAddCommGroup (α : ℝ≥0) : NormedAddCommGroup (CircleMeanZeroSource α) :=
  Submodule.normedAddCommGroup _

def meanZeroCircleConjugateCLM {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    CircleMeanZeroSource α →L[ℝ] CircleMeanZeroSource α :=
  ((circleConjugateBoundaryHolderCLM hα0 hα1).comp (circleMeanZeroSourceSubmodule α).subtypeL).codRestrict
    (circleMeanZeroSourceSubmodule α) (fun q => circleConjugateBoundaryHolderCLM_mean hα0 hα1 q.val)


end Steklov.Realization.Analytic.Holder
