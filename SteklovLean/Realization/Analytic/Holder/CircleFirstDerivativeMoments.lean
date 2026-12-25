module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.Holder.CircleConjugateMeanZeroEquiv
public import SteklovLean.Realization.Analytic.Holder.CircleWeakFirst

@[expose] public section

/-! Actual first derivative Fourier moments and the zero-mean derivative CLM.
The identities follow from genuine integration by parts on the circle. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_aa2cc556_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem circleC1Jet_derivative_mean_zero {α : ℝ≥0} (f : CircleC1Jet α) :
    f.val.2∈circleMeanZeroSourceSubmodule α := by
  have h := angularMoment_first_coordinate_derivative (sourceToContinuousCLM α f.val.1)
    (sourceToContinuousCLM α f.val.2) (circleC1Jet_hasDerivAt f) false 0
  change angularMoment (2*Real.pi) (sourceToContinuousCLM α f.val.2) false 0=0
  simpa only [Bool.false_eq_true,ite_false,Int.cast_zero,mul_zero,zero_mul] using h

def circleC1DerivativeMeanZeroCLM (α : ℝ≥0) : CircleC1Jet α →L[ℝ] CircleMeanZeroSource α :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (circleC1JetSubmodule α).subtypeL).codRestrict
    (circleMeanZeroSourceSubmodule α) circleC1Jet_derivative_mean_zero


end Steklov.Realization.Analytic.Holder
