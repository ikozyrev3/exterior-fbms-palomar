module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherSum

@[expose] public section

/-! Uniform exponential decay of the actual full Green candidate to its
actual zero-mode end constant. This is a value estimate, not a C2 estimate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_1c376d5f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩


theorem filledCylinderHigherMajorant_sum {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) :
    (∑' n, filledCylinderHigherMajorant f n)=
      (64*∑' n : ℕ, 1/((n+2 : ℕ) : ℝ)^2)*‖f‖ := by
  simp only [filledCylinderHigherMajorant,tsum_mul_left]
  ring


end Steklov.Realization.Analytic
