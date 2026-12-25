module

public import SteklovLean.Realization.Analytic.StackingGlued

@[expose] public section

/-! **prop:operator for the stacking: the estimate and the inverse**, uniformly for the forces in a fixed ball. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_93d54be7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `√τ |log τ|ᵏ` tends to zero. -/
theorem eventually_root_log_power (K : ℝ) (k : ℕ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, K * (Real.sqrt τ * |Real.log τ| ^ k) ≤ 1 := by
  have h : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [h.eventually (eventually_coupling_small K k), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with τ hs (ht : 0 < τ) (ht1 : τ < 1)
  have e : Real.exp (-|Real.log τ| / 2) = Real.sqrt τ := by rw [abs_of_neg (Real.log_neg ht ht1), neg_neg, Real.exp_half, Real.exp_log ht]
  rw [e] at hs
  rwa [mul_comm (Real.sqrt τ)]

section
variable {n : ℕ → ℕ} {m : ℕ}


/-- The charts `Z` of the collars, one for each end of a bridge, are charts of the surface. -/
def IsStackingChartFamily (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (q τ C : ℝ)
    (B : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ)
    (outer : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ × ℝ → ℝ) (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient) : Prop :=
  let α := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
  let a := stackingPhysicalAngle n m v z
  let s := stackingPhysicalWaist n m v q τ z
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s α
  ∀ (e : StackBridge n m) (r : Bool), IsStackCollarChart C τ (a (e.1.val + 1) e.2) (stackMiddle a u (e.1.val + 1) e.2, stackMiddleSlope a u (e.1.val + 1) e.2) (u ((endSheet (e, r)).val + 1))
    (B (e.1.val + 1) e.2) (gap (e.1.val + 1) e.2) (outer (e.1.val + 1) e.2) (endSign r) (Z (e, r))

/-- The necks and the sheets meet at the cuts: the end of the neck `e` on the side `r` is the cut of the chart `Z (e, r)`, with the same angle `φ`. -/
def StackingCutsMeet (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (q τ : ℝ) (χ ψ : ℝ → ℝ)
    (B : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ)
    (outer : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ × ℝ → ℝ) (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient) : Prop :=
  let α := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
  let a := stackingPhysicalAngle n m v z
  let s := stackingPhysicalWaist n m v q τ z
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s α
  ∀ (e : StackBridge n m) (r : Bool) (φ : ℝ), |φ| ≤ Real.pi / 2 →
    let S := stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)
    stackFrame (a (e.1.val + 1) e.2) (stackMiddle a u (e.1.val + 1) e.2) (stackMiddleSlope a u (e.1.val + 1) e.2)
      (stackingHalfNeck τ χ ψ S (s (e.1.val + 1) e.2) (stackGapSlope (m + 2) a s α (e.1.val + 1) e.2) (B (e.1.val + 1) e.2) (gap (e.1.val + 1) e.2) (outer (e.1.val + 1) e.2) (endSign r * S, φ)) =
        cutChart (5 / 2 * Real.sqrt τ) (Z (e, r)) (0, φ)
end


end Steklov.Realization.Analytic
