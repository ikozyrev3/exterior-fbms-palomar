module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SteklovLean.Realization.Analytic.Holder.CircleConjugatePoissonBoundary

@[expose] public section

/-! # Actual near integrals about the moving singularity -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Holder
open Set MeasureTheory
local instance localInstance_5fdd2ca5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def shiftedConjugateCenteredIntegrand {α : ℝ≥0} (q : Source (AddCircle (2 * Real.pi)) α)
    (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (h x : ℝ) : ℝ :=
  circleConjugatePoissonKernel p.1.val ((x-h : ℝ) : AddCircle (2 * Real.pi)) *
    (values q (p.2-(x : AddCircle (2 * Real.pi))) - values q (p.2-(h : AddCircle (2 * Real.pi))))

theorem shiftedConjugateCenteredIntegrand_eq_translate {α : ℝ≥0}
    (q : Source (AddCircle (2 * Real.pi)) α) (p : Ioi (0 : ℝ) × AddCircle (2 * Real.pi)) (h x : ℝ) :
    shiftedConjugateCenteredIntegrand q p h x =
      conjugateCenteredIntegrand q (p.1, p.2-(h : AddCircle (2 * Real.pi))) (x-h) := by
  unfold shiftedConjugateCenteredIntegrand conjugateCenteredIntegrand
  have he : (p.2-(h : AddCircle (2 * Real.pi)))-((x-h : ℝ) : AddCircle (2 * Real.pi)) =
      p.2-(x : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_sub]
    abel
  rw [he]


end Steklov.Realization.Analytic.Holder
