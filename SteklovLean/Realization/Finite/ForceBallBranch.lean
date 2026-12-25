module

public import SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite.ForceBallField

/-- Fix the same inverse branch for the interior and boundary estimates.
Separate applications of existential estimates need not select equal radii. -/
def branchRadius (γ b : ℕ) [NeZero γ] [NeZero b] : ℝ :=
  Classical.choose (estimates γ b)

end SteklovLean.Realization.Finite.ForceBallField
