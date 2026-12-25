module

public import SteklovLean.Realization.Finite.AnnulusGraphEndFlat

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Pointwise
namespace SteklovLean.Realization.Finite.SharpMiddle
open ForceBallField ScaledHolder AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
local notation "Plane" => ℝ × ℝ


theorem flat_at_scale {c : ℝ} {f : Plane → ℝ} {x : Plane}
    (hc : 0 < c) (hc1 : c < 1) (hf : ContinuousAt f x)
    (hp : 3+2*|f x| < ‖annulusPosition c x.1 x.2‖) (ρ : ℝ) :
    auxSource c f x.1 x.2 ρ = ρ^2 * euclideanTrace c f x := by
  have h := (relative_flat_source hf hp).2.2
  unfold auxSource at h ⊢
  dsimp only at h ⊢
  rw [mul_comm _ (annulusRadius c x.1^2),mul_assoc] at h
  rw [mul_comm _ (ρ^2),mul_assoc]
  exact congrArg (ρ^2 * ·) (mul_left_cancel₀ (pow_ne_zero 2 (annulusRadius_pos hc hc1 x.1).ne') h)


