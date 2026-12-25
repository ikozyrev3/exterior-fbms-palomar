module

public import SteklovLean.Realization.Analytic.SheetIsomorphism
public import SteklovLean.Realization.Analytic.StackingShifts

@[expose] public section

/-! **prop:operator, lem:continuity: the height spaces of the stacking for the forces `f` and `0` are isomorphic**, sheet by sheet, for `‖f‖ ≤ r` with `r` independent of `τ`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_93ad1d3a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {n : ℕ → ℕ} {m : ℕ}

/-- The marks of the sheet `i` of the stacking with the phases `x`: there are no full centres. -/
def stackingSheetMarks (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (x : StackingFinitePhases n m) (i : Fin (m + 2)) (κ : Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)
    (G : (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)) : SheetMarks 0 (stackHoles n m i) (-(7 / 25)) :=
  ⟨fun j => j.elim0, fun j => j.elim0, stackAngles v x i, κ, G⟩

/-- The common data of the sheets of the stacking. -/
def stackingSheetBase (τ : ℝ) (α : ℝ≥0) (δ : ℝ) : SheetBase (-(7 / 25)) :=
  ⟨filledPole_stacking, by norm_num, stackingRadius |Real.log τ|, mul_pos (by norm_num) (Real.exp_pos _), α, δ⟩

/-- The displacements of the sheet `i`, indexed as the holes of a reference sheet. -/
def stackSheetShift (x₀ x : StackingFinitePhases n m) (i : Fin (m + 2)) : Fin 0 ⊕ Fin (stackHoles n m i) → ℝ × ℝ := Sum.elim (fun j => j.elim0) (stackShift x₀ x i)


end Steklov.Realization.Analytic
