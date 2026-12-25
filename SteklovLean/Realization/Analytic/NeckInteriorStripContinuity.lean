module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! Actual continuity on all inner closed strips implies continuity on the open physical cylinder. -/
noncomputable section
open scoped Topology
namespace Steklov.Realization.Analytic.Neck
open Set

theorem exists_neck_interior_margin {S t : ℝ} (hS : 0 < S) (ht : t ∈ Ioo (-S) S) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ S ∧ t ∈ Ioo (-S+δ) (S-δ) := by
  let δ := min (t+S) (S-t)/2
  have hm : 0 < min (t+S) (S-t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have h0 := min_le_left (t+S) (S-t)
  have h1 := min_le_right (t+S) (S-t)
  refine ⟨δ,by dsimp [δ]; positivity,by dsimp [δ]; linarith,?_⟩
  dsimp [δ]
  constructor <;> linarith


end Steklov.Realization.Analytic.Neck
