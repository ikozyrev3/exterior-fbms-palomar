module

public import SteklovLean.Realization.Analytic.Holder.CircleHigherC1Carrier
public import SteklovLean.Realization.Analytic.NeckCircleC2HighProjection

@[expose] public section

/-! # Exact complete mean-zero C²,alpha and C¹,alpha circle boundary carriers -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Steklov.Realization.Analytic.Neck
local instance localInstance_041631dc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleC1MeanCLM (α : ℝ≥0) : CircleC1Jet α →L[ℝ] ℝ := circleC1MomentCLM α false 0

theorem circleC1MeanCLM_apply (α : ℝ≥0) (f : CircleC1Jet α) :
    circleC1MeanCLM α f = circleMean (2 * Real.pi) (values f.val.1) := by
  change angularMoment (2 * Real.pi) (values f.val.1) false 0 = _
  simp only [angularMoment,realAngularMode,Bool.false_eq_true,ite_false,circleCosine,fourier_zero,Complex.one_re,one_mul,circleMean]

def circleMeanZeroC2Submodule (α : ℝ≥0) : Submodule ℝ (CircleC2Jet α) := (circleC2MeanCLM α).ker

def circleMeanZeroC1Submodule (α : ℝ≥0) : Submodule ℝ (CircleC1Jet α) := (circleC1MeanCLM α).ker

abbrev CircleMeanZeroC2Jet (α : ℝ≥0) := circleMeanZeroC2Submodule α
abbrev CircleMeanZeroC1Jet (α : ℝ≥0) := circleMeanZeroC1Submodule α

theorem mem_circleMeanZeroC2Submodule_iff {α : ℝ≥0} (f : CircleC2Jet α) :
    f ∈ circleMeanZeroC2Submodule α ↔ circleMean (2 * Real.pi) f.val.1 = 0 := by
  change circleC2MeanCLM α f = 0 ↔ _
  rw [circleC2MeanCLM_apply]

theorem mem_circleMeanZeroC1Submodule_iff {α : ℝ≥0} (f : CircleC1Jet α) :
    f ∈ circleMeanZeroC1Submodule α ↔ circleMean (2 * Real.pi) (values f.val.1) = 0 := by
  change circleC1MeanCLM α f = 0 ↔ _
  rw [circleC1MeanCLM_apply]

theorem isClosed_circleMeanZeroC2Submodule (α : ℝ≥0) :
    IsClosed (circleMeanZeroC2Submodule α : Set (CircleC2Jet α)) := (circleC2MeanCLM α).isClosed_ker


instance circleMeanZeroC2JetCompleteSpace (α : ℝ≥0) : CompleteSpace (CircleMeanZeroC2Jet α) :=
  (isClosed_circleMeanZeroC2Submodule α).completeSpace_coe


end Steklov.Realization.Analytic.Holder
