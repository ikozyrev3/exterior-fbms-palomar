module

public import SteklovLean.Realization.Analytic.Holder.CircleRobinSeries

@[expose] public section

/-! Exact removal of a genuinely vanishing first harmonic in the
norm-convergent circle Robin series. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Neck
local instance localInstance_62eb019d_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circleRobinSeriesTerm_first_zero {α : ℝ≥0} (c : ℝ) (g : CircleC1Jet α)
    (hg : ∀ sine : Bool, continuousAngularMomentCLM sine 1 (sourceToContinuousCLM α g.val.1)=0) :
    circleRobinSeriesTerm c g false 0=0 := by
  ext θ
  simp only [circleRobinSeriesTerm,circleRobinSeriesAmplitude,circleRobinCoefficient,
    ContinuousMap.coe_mk,ContinuousMap.zero_apply,Nat.zero_add,Nat.cast_one,Bool.false_eq_true,ite_false]
  rw [hg false,hg true]
  simp


end Steklov.Realization.Analytic.Holder
