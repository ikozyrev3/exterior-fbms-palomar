module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import SteklovLean.Realization.Analytic.Interface.ForceProfileCutoff

@[expose] public section

/-! The cut-off of the force profile exists: a smooth even bump function with support in `(-1, 1)`. -/
noncomputable section
open scoped ContDiff
namespace Steklov.Realization.Analytic
open Interface

/-- **A cut-off with the properties of `ForceProfileCutoff` exists.** -/
theorem exists_forceProfileCutoff : Nonempty ForceProfileCutoff := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨f, f.contDiff, fun x => f.neg x, fun t => f.nonneg, ⟨0, ?_⟩, ?_⟩⟩
  · rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [f]))]
    exact one_ne_zero
  · rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    intro x hx
    have h1 : f.rOut = 1 / 2 := rfl
    rw [h1] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩


end Steklov.Realization.Analytic
