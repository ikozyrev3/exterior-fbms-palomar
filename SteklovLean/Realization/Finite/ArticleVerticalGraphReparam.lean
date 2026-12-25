module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! An exact inverse-function-theorem adapter for turning a regular
two-dimensional parametrized surface into a local vertical graph. -/
noncomputable section
open scoped ContDiff
namespace SteklovLean.Realization.Finite

/-- The horizontal coordinates of a parametrized surface written in vertical
coordinates. -/
def articleHorizontalProjection
    (F : (ℝ × ℝ) → ((ℝ × ℝ) × ℝ)) : (ℝ × ℝ) → (ℝ × ℝ) :=
  fun p => (F p).1


end SteklovLean.Realization.Finite


