module

public import SteklovLean.Realization.Analytic.Holder.CircleMeanZeroCarriers
public import SteklovLean.Realization.Analytic.Holder.CircleZeroMeanPrimitiveHolder

@[expose] public section

/-! Actual bounded periodic C2 solution of u''=q with zero Haar mean. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_dfa730e1_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def circleSecondPrimitiveCLM {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    CircleMeanZeroSource α →L[ℝ] CircleC2Jet α :=
  let P := zeroMeanCirclePrimitiveHolderCLM hα1
  let I := (circleMeanZeroSourceSubmodule α).subtypeL
  let V := (sourceToContinuousCLM α).comp I
  let A := ((V.comp P).comp P).prod ((V.comp P).prod I)
  A.codRestrict (circleC2JetSubmodule α) (fun q => by
    apply (mem_circleC2JetSubmodule_iff _).mpr
    exact ⟨zeroMeanCirclePrimitiveHolderCLM_hasDerivAt hα1 (P q),
      zeroMeanCirclePrimitiveHolderCLM_hasDerivAt hα1 q⟩)


theorem circleSecondPrimitiveCLM_mem_meanZero {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (q : CircleMeanZeroSource α) : circleSecondPrimitiveCLM hα1 q∈circleMeanZeroC2Submodule α := by
  apply (mem_circleMeanZeroC2Submodule_iff _).mpr
  exact circleMeanZeroSource_integral_zero α
    (zeroMeanCirclePrimitiveHolderCLM hα1 (zeroMeanCirclePrimitiveHolderCLM hα1 q))

def meanZeroCircleSecondPrimitiveCLM {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    CircleMeanZeroSource α →L[ℝ] CircleMeanZeroC2Jet α :=
  (circleSecondPrimitiveCLM hα1).codRestrict (circleMeanZeroC2Submodule α)
    (circleSecondPrimitiveCLM_mem_meanZero hα1)


end Steklov.Realization.Analytic.Holder
