module

public import SteklovLean.Realization.Analytic.FilledFirstRobinField

@[expose] public section

/-! Actual first-mode Green branches with the source sign fixed by jump one. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledFirstGreenLeft (c a s t : ℝ) : ℝ :=
  -(firstField s/filledFirstDenominator c a)*filledFirstRobin c a t

def filledFirstGreenRight (c a s t : ℝ) : ℝ :=
  -(filledFirstRobin c a s/filledFirstDenominator c a)*firstField t


end Steklov.Realization.Analytic
