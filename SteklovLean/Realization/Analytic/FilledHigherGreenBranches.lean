module

public import SteklovLean.Realization.Analytic.FilledHigherRobinField

@[expose] public section

/-! Actual higher-mode Green branches. The derivative jump is exactly +1.
No distributional identity or source inverse is inferred without integration. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Neck

def filledHigherGreenLeft (k c d a s t : ℝ) : ℝ :=
  (-filledModeDecaying k a s/(2*k*(k^2-1)))*filledModeRobin k c d a t

def filledHigherGreenRight (k c d a s t : ℝ) : ℝ :=
  (-filledModeRobin k c d a s/(2*k*(k^2-1)))*filledModeDecaying k a t


end Steklov.Realization.Analytic
