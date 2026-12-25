module

public import SteklovLean.Realization.Analytic.Holder.CircleFirstDerivativeMoments
public import SteklovLean.Realization.Analytic.Holder.CircleSecondPrimitive

@[expose] public section

/-! The explicit bounded trace inverse candidate Gamma(-H(g')). Its second
coordinate and estimates are proved; identification with |frequency| remains
separate from construction. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_2e5a9193_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def traceAbsInverseCandidateSourceCLM {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    CircleMeanZeroC1Jet α →L[ℝ] CircleMeanZeroSource α :=
  (-meanZeroCircleConjugateCLM hα0 hα1).comp
    ((circleC1DerivativeMeanZeroCLM α).comp (circleMeanZeroC1Submodule α).subtypeL)


def traceAbsInverseCandidateCLM {α : ℝ≥0} (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) :
    CircleMeanZeroC1Jet α →L[ℝ] CircleMeanZeroC2Jet α :=
  (meanZeroCircleSecondPrimitiveCLM hα1.le).comp (traceAbsInverseCandidateSourceCLM hα0 hα1)

theorem traceAbsInverseCandidateCLM_second {α : ℝ≥0}
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)<1) (g : CircleMeanZeroC1Jet α) :
    (traceAbsInverseCandidateCLM hα0 hα1 g).val.val.2.2=
      -(circleConjugateBoundaryHolderCLM hα0 hα1 g.val.val.2) := rfl


end Steklov.Realization.Analytic.Holder
