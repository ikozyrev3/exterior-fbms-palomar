module

public import SteklovLean.Realization.Analytic.Holder.CircleC1Jet
public import SteklovLean.Realization.Analytic.NeckContinuousMoments

@[expose] public section

/-! # Closed higher C¹,alpha traces using actual angular moments -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Steklov.Realization.Analytic.Neck

def circleC1MomentCLM (α : ℝ≥0) (sine : Bool) (n : ℤ) : CircleC1Jet α →L[ℝ] ℝ :=
  (continuousAngularMomentCLM sine n).comp ((sourceToContinuousCLM α).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (circleC1JetSubmodule α).subtypeL))

def circleHigherC1Submodule (α : ℝ≥0) : Submodule ℝ (CircleC1Jet α) :=
  ⨅ sine : Bool, ⨅ n : Fin 2, (circleC1MomentCLM α sine (n.val : ℤ)).ker


theorem mem_circleHigherC1Submodule_iff {α : ℝ≥0} (f : CircleC1Jet α) :
    f ∈ circleHigherC1Submodule α ↔ ∀ (sine : Bool) (n : Fin 2),
      angularMoment (2 * Real.pi) (values f.val.1) sine (n.val : ℤ) = 0 := by
  simp only [circleHigherC1Submodule,Submodule.mem_iInf,LinearMap.mem_ker]
  rfl


end Steklov.Realization.Analytic.Holder
