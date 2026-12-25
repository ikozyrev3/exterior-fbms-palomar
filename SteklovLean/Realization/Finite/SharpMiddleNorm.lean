module

public import SteklovLean.Realization.Finite.AnnulusGraphEndWeight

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

theorem scaled_pair_norm {α M r : ℝ} {T : Set Plane} (ha : 0 < α) (ha1 : α < 1)
    (hr : 0 < r) (hM : 0 ≤ M) (u : Plane → ℝ)
    (hm : ∀ x ∈ T, |u x| ≤ M)
    (hh : ∀ x ∈ T, ∀ y ∈ T, r^α * |u x-u y| ≤ M*dist x y^α) :
    MemScaledHolder T 0 α r u ∧ scaledHolderNorm T 0 α r u ≤ 2*M := by
  have hp : 0 < r^α := by positivity
  have h (x) (hx : x ∈ T) (y) (hy : y ∈ T) : |u x-u y| ≤ M/r^α*dist x y^α := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact hh x hx y hy
  have hc := (pair_norm ha ha1 hM (by positivity) u hm h).1.2.2.2.1.continuousOn
  obtain ⟨hu,hn⟩ := memScaledHolder_zero_of_bounds u ha ha1 hr hM
    (by positivity : 0 ≤ M/r^α) hc hm
    (fun x hx y hy => by simpa only [dist_eq_norm,Real.norm_eq_abs] using h x hx y hy)
  rw [mul_div_cancel₀ _ hp.ne',← two_mul] at hn
  exact ⟨hu,hn⟩


